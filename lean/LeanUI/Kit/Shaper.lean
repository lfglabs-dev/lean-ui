import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Text
import LeanUI.Vulkan
import LeanUI.Runtime
import LeanUI.Kit.Theme
import LeanUI.Kit.AppShell
/-!
# LeanUI.Kit.Shaper — Runtime 3-Font Triad Shaper (`IBM Plex Sans`, `Michelangelus`, `Lilex`) & Headless Golden Helper

Connects pure `LeanUI.Kit` widget trees to `LeanUI.Text` (HarfBuzz + FreeType + `4×4` supersampled
vector icons) and `LeanUI.Vulkan` (CPU & Vulkan 1.3 offscreen/swapchain rendering):
- Opens the canonical 3-font triad (`IBM Plex Sans` regular/medium/semibold/bold, `Michelangelus`
  for `FontRole.editorialProse`, and `Lilex` for `FontRole.monoCode` with OpenType `"tnum,calt,liga"`).
- Shapes synthetic runs (`unshapedRun`) with quarter-pixel subpixel glyph positioning and single-line
  ellipsis (`"…"`) clipping, and rasterizes `[0..160]` `.vectorIcon` strokes into `GlyphAtlasCache`.
-/
namespace LeanUI.Kit.Shaper

open LeanUI
open LeanUI.Kit.Theme
open LeanUI.Kit.AppShell

/-- Opened font faces for the canonical 3-font triad (zero Font Awesome handles). -/
structure KitFontBank where
  sans : Text.FontHandle
  sansMedium : Text.FontHandle
  sansSemibold : Text.FontHandle
  sansBold : Text.FontHandle
  serif : Text.FontHandle
  mono : Text.FontHandle
  deriving Inhabited

namespace KitFontBank

def openDefault (triad : FontTriad := canonicalFonts) : IO KitFontBank := do
  let sans ← Text.openFont 11 triad.sansFontconfig
  let sansMedium ← Text.openFont 12 triad.sansMediumFontconfig
  let sansSemibold ← Text.openFont 13 triad.sansSemiboldFontconfig
  let sansBold ← Text.openFont 14 triad.sansBoldFontconfig
  let serif ← Text.openFont 15 triad.serifFontconfig
  let mono ← Text.openFont 16 triad.monoFontconfig
  return { sans, sansMedium, sansSemibold, sansBold, serif, mono }

def close (b : KitFontBank) : IO Unit := do
  Text.closeFont b.sans
  Text.closeFont b.sansMedium
  Text.closeFont b.sansSemibold
  Text.closeFont b.sansBold
  Text.closeFont b.serif
  Text.closeFont b.mono

/-- Select the exact font face for a `TextStyle` across the 3-font triad. -/
def faceFor (b : KitFontBank) (st : TextStyle) : Text.FontHandle :=
  if st.monospace || st.role == .monoCode then
    if b.mono.facePtr != 0 then b.mono else b.sans
  else if st.role == .editorialProse then
    if b.serif.facePtr != 0 then b.serif else b.sans
  else if st.weight >= 700 && b.sansBold.facePtr != 0 then b.sansBold
  else if st.weight >= 600 && b.sansSemibold.facePtr != 0 then b.sansSemibold
  else if st.weight >= 500 && b.sansMedium.facePtr != 0 then b.sansMedium
  else b.sans

/-- OpenType feature string passed to HarfBuzz for `st`. -/
@[inline] def featuresFor (st : TextStyle) : String :=
  if st.tabularNums then
    if st.ligatures then "tnum,calt,liga" else "tnum,-liga,-calt"
  else if !st.ligatures then "-liga,-calt"
  else ""

end KitFontBank

/-- Build an `O(|s|)` UTF-8 byte-offset -> Unicode scalar-index lookup table of size `s.utf8ByteSize + 1`. -/
def buildUtf8ByteToScalar (s : String) : Array Nat := Id.run do
  let mut arr : Array Nat := Array.mkEmpty (s.utf8ByteSize + 1)
  let mut idx : Nat := 0
  for ch in s.toList do
    for _ in [0 : ch.utf8Size] do
      arr := arr.push idx
    idx := idx + 1
  arr := arr.push idx
  return arr

/-- Shape a UTF-8 string into `List InlineRun` with quarter-pixel subpixel glyph positioning,
word-local Unicode scalar `cluster` offsets, ligature `innerStops`, OpenType feature support
(`tnum,calt,liga` on `Lilex` metrics/code), and O(1) `GlyphAtlasCache.resolvedMap` memoization
for runs `≤ maxShapeCacheBytes` (re-applying `style` on hit so color/underline never collide, `W8-1`). -/
def shapeKitTextRun (ac : Text.GlyphAtlasCache) (face : Text.FontHandle) (scale120 : Nat)
    (style : TextStyle) (features : String) (text : String) :
    IO (Text.GlyphAtlasCache × List InlineRun) := do
  if text.isEmpty then
    return (ac, [])
  let devSize64 : UInt32 := ((style.sizeSub * scale120 + scaleDen / 2) / scaleDen).toUInt32
  if face.facePtr != 0 then
    let cacheable := text.utf8ByteSize ≤ Text.maxShapeCacheBytes
    let rkey : Text.ResolvedRunKey := {
      fontId := face.fontId
      face := face.facePtr
      scale := scale120
      sizeSub := style.sizeSub
      text := text
      features := features
    }
    if cacheable then
      if let some (acHit, hitRun) := ac.lookupResolvedRun rkey style then
        return (acHit, [hitRun])
    let (ac', shaped) ← Text.shapeWithFallback ac face devSize64 text features
    let chars := text.toList.toArray
    let nScalars := chars.size
    let byteToScalar := buildUtf8ByteToScalar text
    let localScalars : Array Nat :=
      if byteToScalar.isEmpty then shaped.map (·.2.cluster.toNat)
      else shaped.map fun (_, sg) => byteToScalar[min sg.cluster.toNat (byteToScalar.size - 1)]!
    let mut curAc := ac'
    let mut glyphs : Array ShapedGlyph := #[]
    let scDen : Int := scaleDen
    let scNum : Int := if scale120 == 0 then 120 else scale120
    let mut penDev64 : Int := 0
    for idx in [0 : shaped.size] do
      let (glyphFace, sg) := shaped[idx]!
      let s0 := localScalars[idx]!
      let isGroupHead := idx == 0 || localScalars[idx - 1]! != s0
      let inner : List Nat :=
        if !isGroupHead then []
        else Id.run do
          let mut j := idx + 1
          while j < localScalars.size && localScalars[j]! == s0 do
            j := j + 1
          let s1 :=
            if j < localScalars.size && localScalars[j]! > s0 then localScalars[j]!
            else if idx > 0 && localScalars[idx - 1]! > s0 then localScalars[idx - 1]!
            else nScalars
          return ligatureInnerStops chars s0 s1
      let glyphDev64 := penDev64 + sg.xOffset64
      let fraction := glyphDev64 % 64
      let subpx := (fraction.toNat / 16).toUInt32
      let (acG, entry) ← Text.getOrRasterizeGlyph curAc glyphFace sg.glyphId devSize64 subpx
      curAc := acG
      let advSubNat : SubPx := ((max 0 sg.xAdvance64 * scDen) / scNum).toNat
      let xOffSub : Int := ((sg.xOffset64 - fraction) * scDen) / scNum
      let yOffSub : Int := (sg.yOffset64 * scDen) / scNum
      glyphs := glyphs.push {
        glyphId := sg.glyphId.toNat
        cluster := s0
        xAdvance := advSubNat
        yAdvance := 0
        xOffset := xOffSub
        yOffset := yOffSub
        atlasSrc := entry.uv
        atlasPage := entry.page
        sizePx := (entry.uv.w.toNat, entry.uv.h.toNat)
        bearingPx := (entry.bearingX, entry.bearingY)
        isColor := entry.isColor
        innerStops := inner
      }
      penDev64 := penDev64 + sg.xAdvance64
    let run : InlineRun := {
      scalarLen := some nScalars
      glyphs := glyphs.toList
      style := style
      allowBreakAfter := true
      hardBreakAfter := false
    }
    let nextAc :=
      if !cacheable then curAc
      else curAc.insertResolvedRun rkey run
    return (nextAc, [run])
  else
    return (ac, [{ unshapedRun style text with scalarLen := some text.length, isSynthetic := false }])

/-- Array wrapper around pure `LeanUI.clipInlineRunsEllipsisList` (`W8-2` cure). -/
@[inline] def clipInlineRunsEllipsis (maxWidth : SubPx) (shapedRuns : Array InlineRun) (dots : List InlineRun) :
    Array InlineRun :=
  (clipInlineRunsEllipsisList maxWidth shapedRuns.toList dots).toArray

/-- Recursively shape every synthetic `.text` run and rasterize every `[0..160]` `.vectorIcon` in `node`. -/
partial def shapeKitWidgetTree (fonts : KitFontBank) (ac : Text.GlyphAtlasCache)
    (scale120 : Nat) (node : WidgetNode) (hideCaret : Bool := false) : IO (Text.GlyphAtlasCache × WidgetNode) := do
  match node with
  | .mk wid focusable hitTestable style payload children =>
    let mut curAc := ac
    let newPayload ←
      match payload with
      | .vectorIcon paths color badgeBg strokeTenths =>
        let w0 := scaleSubPx scale120 (if badgeBg.isSome then pxToSub 10 else style.minWidth)
        let h0 :=
          if badgeBg.isSome then w0
          else if style.minHeight > 0 then scaleSubPx scale120 style.minHeight
          else w0
        let (ac', entry) := curAc.getOrRasterizeIcon paths (max 1 w0) (max 1 h0) strokeTenths
        curAc := ac'
        pure (WidgetPayload.iconMask entry.page entry.uv color badgeBg)
      | .text lineHeightSub runs caret =>
        let mut shapedRuns : Array InlineRun := #[]
        for r in runs do
          if r.isSynthetic && !r.glyphs.isEmpty then
            let txt := String.ofList (r.glyphs.map fun g => Char.ofNat g.glyphId)
            let face := fonts.faceFor r.style
            let feats := KitFontBank.featuresFor r.style
            let (ac', rs) ← shapeKitTextRun curAc face scale120 r.style feats txt
            curAc := ac'
            -- Shift `shapeKitTextRun`'s word-local Unicode scalar clusters and ligature `innerStops`
            -- by `r.editorStart` when part of an editable text field (Bug L5 / ClusterCaretSpec / Wave 6).
            let baseStart := r.editorStart.getD 0
            for sr in rs do
              let mappedGlyphs :=
                if baseStart == 0 then sr.glyphs
                else sr.glyphs.map fun g =>
                  { g with
                    cluster := baseStart + g.cluster
                    innerStops := g.innerStops.map (baseStart + ·) }
              shapedRuns := shapedRuns.push { sr with
                editorStart := r.editorStart
                scalarLen := some txt.length
                glyphs := mappedGlyphs
                allowBreakAfter := r.allowBreakAfter
                hardBreakAfter := r.hardBreakAfter }
          else
            shapedRuns := shapedRuns.push r
        -- Single-line ellipsis (`"…"`) clipping for non-editable fixed-width clipped labels only
        -- (editable `caret.isSome` widgets scroll/clip without corrupting editor cluster indices).
        -- Walks across all runs (`clipInlineRunsEllipsis`) so multi-run labels retain full prefix runs (`W8-2`).
        if style.clip && style.maxWidth > 0 && caret.isNone then
          let runList := shapedRuns.toList
          let total := inlineRunsAdvanceSub runList
          if total > style.maxWidth && !shapedRuns.isEmpty then
            let dotStyle := ellipsisStyleForRunsAux style.maxWidth 0 shapedRuns[0]!.style runList
            let face := fonts.faceFor dotStyle
            let (ac', dots) ← shapeKitTextRun curAc face scale120 dotStyle "" "…"
            curAc := ac'
            shapedRuns := (clipInlineRunsEllipsisList style.maxWidth runList dots).toArray
        let caret' := if hideCaret then caret.map (fun c => { c with hideBar := true }) else caret
        pure (WidgetPayload.text lineHeightSub shapedRuns.toList caret')
      | other => pure other
    let mut shapedChildren : Array WidgetNode := #[]
    for c in children do
      let (ac', c') ← shapeKitWidgetTree fonts curAc scale120 c hideCaret
      curAc := ac'
      shapedChildren := shapedChildren.push c'
    return (curAc, .mk wid focusable hitTestable style newPayload shapedChildren.toList)

/-- Convert pure `LayoutScrollBox` descriptors from `LeanUI.Kit.AppShell` into `Runtime.ScrollRegion`s. -/
@[inline] def toScrollRegions (boxes : List LayoutScrollBox) : List Runtime.ScrollRegion :=
  boxes.map fun b =>
    { id := b.id
      bounds := b.bounds
      limitY := b.limitY
      offsetY := b.offsetY
      textLines := b.textLines
      hasScrollbar := b.hasScrollbar }

/-- Build a `TreeShaper Text.GlyphAtlasCache` closure from an open `KitFontBank` (handling
`beginUploads` / `finishUploads` for incremental GPU glyph atlas uploads). -/
@[inline] def toTreeShaper (fonts : KitFontBank) : TreeShaper Text.GlyphAtlasCache :=
  fun ac sc node => do
    let (ac', shaped) ← shapeKitWidgetTree fonts ac.beginUploads sc node
    return (ac'.finishUploads, shaped)

/-- Render an `AppShellFrameSpec` offscreen to a deterministic PNG file (`outFile`) at logical
`(widthPx, heightPx)` and `scale120`, simulating a realistic subtle wallpaper backdrop behind the
frosted sidebar so `78%` (`0xC7`) / `86%` (`0xDB`) frosted translucency is visibly verifiable in goldens! -/
def renderShellGoldenToPng (fonts : KitFontBank) (widthPx heightPx scale120 : Nat)
    (spec : AppShellFrameSpec) (outFile : System.FilePath)
    (images : ImageStore := #[]) : IO Unit := do
  let sc := max 1 scale120
  let devW := (widthPx * sc) / 120
  let devH := (heightPx * sc) / 120
  let atlas0 : Text.GlyphAtlasCache := { pageWidth := 1024, pageHeight := 1024, pad := 1 }
  let (atlas, _, shellScene, _, _) ←
    composeAppShellScene (toTreeShaper fonts) atlas0 devW devH sc spec
  -- Place a subtle simulated desktop backdrop under the frosted sidebar (`x < sbDevW`) so headless
  -- PNG renders exhibit the exact frosted `0xC7` / `0xDB` alpha blend instead of raw black transparency.
  let sbDevW := spec.layout.effectiveSidebarWidthDev sc
  let backdrop : Scene :=
    if sbDevW > 0 then
      let c0 : Color := if spec.theme.isDark then 0x1E2430FF else 0xEAE6DCFF
      let c1 : Color := if spec.theme.isDark then 0x151820FF else 0xDFDBD0FF
      #[.linear ⟨0, 0, (sbDevW : Int), (devH : Int)⟩ c0 c1 135 0]
    else #[]
  let fullScene := backdrop ++ shellScene
  if let some parent := outFile.parent then
    IO.FS.createDirAll parent
  -- Render via Vulkan 1.3 offscreen readback when available, falling back to exact CPU rasterizer
  let mut wroteGpu := false
  if let .ok rb0 ← Vk.createOffscreenReadback false true then
    try
      let (rb1, res) ← Vk.renderOffscreenInstanced rb0 devW devH 0x000000FF atlas fullScene (images := images)
      Vk.destroyOffscreenReadback rb1
      if let .ok gpuFb := res then
        let vkCtx : Vulkan.VulkanContext := { width := devW, height := devH, framebuffer := gpuFb }
        Vulkan.writeFramebufferPNG vkCtx outFile
        wroteGpu := true
    catch _ =>
      Vk.destroyOffscreenReadback rb0
  if !wroteGpu then
    let (cpuFb, _) := Vulkan.rasterizeScene devW devH 0x000000FF atlas fullScene images
    let vkCtx : Vulkan.VulkanContext := { width := devW, height := devH, framebuffer := cpuFb }
    Vulkan.writeFramebufferPNG vkCtx outFile

end LeanUI.Kit.Shaper
