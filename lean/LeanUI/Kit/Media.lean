import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
import LeanUI.Kit.Selection
/-!
# LeanUI.Kit.Media — 2-Tier Slot-0 Sheet LRU `ImageBank`, Directional Prefetch & `VirtualMasonryGrid` (`0` FFI)

Shared high-throughput media primitives for Folio Photos and Fuji Bridge v2:
- **`ImageTierBank` & `TwoTierImageBank`**:
  - `LeanUI`'s Vulkan 1.3 pipeline binds `ImageStore[0]` (`Prim.image 0 src dst rad gen`) as its single
    active GPU image texture. To render 60+ photo thumbnails simultaneously at 60 FPS on **both
    hardware Vulkan 1.3 GPU and CPU** in a single instanced draw batch (zero shader changes!),
    `ImageTierBank` packs up to `gridCols × gridRows` (`8 × 8 = 64` or `8 × 12 = 96`) LRU thumbnails
    into a tiled RGBA8 **Slot-0 Thumbnail Sheet** (`sheetWidth × sheetHeight`, `256 × 256` cells,
    `2px` gutter preventing linear/nearest bleed) with a monotonically increasing `sheetGeneration`.
  - Meanwhile, the `viewer` tier holds bounded LRU full-resolution `RasterImage`s (`1400px..4096px`),
    and `TwoTierImageBank.toImageStore (activeViewerKey? := ...)` binds either the active fullscreen
    Lightbox photo or the tiled Thumbnail Sheet at `ImageStore[0]`!
- **`directionalPrefetchKeys`**: orders neighbor prefetch keys around `[firstVis..lastVis]`,
  weighting active scroll direction `3:1` over trailing direction.
- **`aspectCropSrc`**: aspect-preserving center-crop source `Rect` inside `(imgW, imgH)` for
  destination `(dstW, dstH)` so mixed portrait/landscape photos never stretch or distort.
- **`VirtualMasonryGrid`**: aspect-preserving multi-column masonry / uniform-aspect grid layout,
  viewport culling with overscan, hit-testing (`hitTileAt`), and multi-selection rings + check badges.
-/
namespace LeanUI.Kit.Media

open LeanUI
open LeanUI.Kit
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons

/-- Aspect-preserving center-crop source `Rect` inside `(imgW, imgH)` for destination `(dstW, dstH)`. -/
def aspectCropSrc (imgW imgH dstW dstH : Nat) : Rect :=
  if imgW == 0 || imgH == 0 || dstW == 0 || dstH == 0 then ⟨0, 0, 0, 0⟩
  else if imgW * dstH == imgH * dstW then
    ⟨0, 0, (imgW : Int), (imgH : Int)⟩
  else if imgW * dstH > imgH * dstW then
    let cropW := max 1 ((imgH * dstW) / dstH)
    let x0 := (imgW - min imgW cropW) / 2
    ⟨(x0 : Int), 0, (cropW : Int), (imgH : Int)⟩
  else
    let cropH := max 1 ((imgW * dstH) / dstW)
    let y0 := (imgH - min imgH cropH) / 2
    ⟨0, (y0 : Int), (imgW : Int), (cropH : Int)⟩

/-- One cached entry inside an `ImageTierBank`, recording both its standalone `RasterImage` and its
sub-rectangle inside the tiled Slot-0 Thumbnail Sheet (`sheetRect`). -/
structure ImageSlotEntry where
  key : String
  slot : Nat
  image : RasterImage
  sheetRect : Rect := ⟨0, 0, 0, 0⟩
  lastUsedTick : Nat
  deriving Inhabited

/-- Bounded LRU texture bank with an optional packed RGBA8 Slot-0 Thumbnail Sheet for single-batch
Vulkan 1.3 GPU instanced grid rendering. -/
structure ImageTierBank where
  capacity : Nat := 64
  packSheet : Bool := true
  gridCols : Nat := 8
  cellSizePx : Nat := 256
  sheetWidth : Nat := 2048
  sheetHeight : Nat := 2048
  sheetRgba : ByteArray := ByteArray.empty
  tick : Nat := 0
  nextGeneration : Nat := 1
  entries : Array ImageSlotEntry := #[]
  /-- Cells rewritten since the sheet was last materialized; cleared once `toSheetRasterImage` consumes them. -/
  pendingDirty : Array Rect := #[]
  /-- `true` once the sheet has been materialized, so later updates upload only `pendingDirty`. -/
  sheetUploaded : Bool := false
  deriving Inhabited

namespace ImageTierBank

def create (capacity : Nat := 64) (packSheet : Bool := true) (cellSizePx : Nat := 256) : ImageTierBank :=
  let cap := max 1 capacity
  let cols := 8
  let rows := max 1 ((cap + cols - 1) / cols)
  let cell := max 32 cellSizePx
  let sw := if packSheet then cols * cell else 0
  let sh := if packSheet then rows * cell else 0
  let bytes := if packSheet then ByteArray.mk (Array.replicate (sw * sh * 4) 0) else ByteArray.empty
  { capacity := cap
    packSheet := packSheet
    gridCols := cols
    cellSizePx := cell
    sheetWidth := sw
    sheetHeight := sh
    sheetRgba := bytes }

end ImageTierBank

/-- Rounded average of a premultiplied channel: `(sum + count / 2) / count`, or `0` when `count = 0`. -/
def boxAvgChannel (sum count : Nat) : Nat :=
  if count == 0 then 0 else (sum + count / 2) / count

/-- Source footprint `[s0, s1)` of destination pixel `d` when scaling `srcDim` into `dstDim`.
`s1` is at least `s0 + 1` and, when `0 < dstDim` and `d < dstDim`, stays inside `srcDim`. -/
def footprintRange (d srcDim dstDim : Nat) : Nat × Nat :=
  if dstDim == 0 then (0, 0)
  else
    let s0 := d * srcDim / dstDim
    let s1raw := (d + 1) * srcDim / dstDim
    (s0, max (s0 + 1) s1raw)

namespace ImageTierBank

/-- Blit/downsample `src` into cell `slot` of `sheetRgba` (leaving a `2px` border inside the cell),
returning `(updatedSheetRgba, subRectInSheet)`. A 1:1 fit copies each row with `ByteArray.copySlice`.
Any other fit averages the premultiplied RGBA box of `footprintRange`. That box filter removes
aliasing at downscale ratios ≥ 2×, where every destination pixel covers at least a 2×2 source
block; milder downscales still average their footprint but do not fully band-limit. -/
private def blitIntoSheetCell (bank : ImageTierBank) (slot : Nat) (src : RasterImage) :
    ByteArray × Rect := Id.run do
  if !bank.packSheet || !src.hasPixels || bank.sheetWidth == 0 || bank.sheetHeight == 0 then
    return (bank.sheetRgba, ⟨0, 0, 0, 0⟩)
  let col := slot % bank.gridCols
  let row := slot / bank.gridCols
  let pad := 2
  let maxInner := bank.cellSizePx - min bank.cellSizePx (2 * pad)
  if maxInner == 0 || (row + 1) * bank.cellSizePx > bank.sheetHeight then
    return (bank.sheetRgba, ⟨0, 0, 0, 0⟩)
  -- Fit `(src.width, src.height)` inside `maxInner × maxInner` preserving aspect ratio
  let (dw, dh) : Nat × Nat :=
    if src.width ≤ maxInner && src.height ≤ maxInner then
      (max 1 src.width, max 1 src.height)
    else if src.width ≥ src.height then
      (maxInner, max 1 ((src.height * maxInner) / max 1 src.width))
    else
      (max 1 ((src.width * maxInner) / max 1 src.height), maxInner)
  let ox := col * bank.cellSizePx + pad
  let oy := row * bank.cellSizePx + pad
  let mut sheet := bank.sheetRgba
  let sw := bank.sheetWidth
  if src.width == dw && src.height == dh then
    -- 1:1: one row copy per scanline, no per-pixel `set!`.
    for dy in [:dh] do
      let dstOff := ((oy + dy) * sw + ox) * 4
      let srcOff := (dy * src.width) * 4
      if srcOff + dw * 4 ≤ src.rgba.size && dstOff + dw * 4 ≤ sheet.size then
        sheet := src.rgba.copySlice srcOff sheet dstOff (dw * 4)
  else
    for dy in [:dh] do
      let (sy0, sy1) := footprintRange dy src.height dh
      let dstRowOff := ((oy + dy) * sw + ox) * 4
      for dx in [:dw] do
        let (sx0, sx1) := footprintRange dx src.width dw
        let mut sumR : Nat := 0
        let mut sumG : Nat := 0
        let mut sumB : Nat := 0
        let mut sumA : Nat := 0
        let mut count : Nat := 0
        for sy in [sy0:sy1] do
          for sx in [sx0:sx1] do
            let sIdx := (sy * src.width + sx) * 4
            if sIdx + 4 ≤ src.rgba.size then
              sumR := sumR + (src.rgba.get! sIdx).toNat
              sumG := sumG + (src.rgba.get! (sIdx + 1)).toNat
              sumB := sumB + (src.rgba.get! (sIdx + 2)).toNat
              sumA := sumA + (src.rgba.get! (sIdx + 3)).toNat
              count := count + 1
        let dIdx := dstRowOff + dx * 4
        if count > 0 && dIdx + 4 ≤ sheet.size then
          sheet := sheet.set! dIdx (UInt8.ofNat (boxAvgChannel sumR count))
          sheet := sheet.set! (dIdx + 1) (UInt8.ofNat (boxAvgChannel sumG count))
          sheet := sheet.set! (dIdx + 2) (UInt8.ofNat (boxAvgChannel sumB count))
          sheet := sheet.set! (dIdx + 3) (UInt8.ofNat (boxAvgChannel sumA count))
  return (sheet, ⟨(ox : Int), (oy : Int), (dw : Int), (dh : Int)⟩)

/-- Lookup an entry by `key` without mutating LRU order. -/
def peekEntry? (bank : ImageTierBank) (key : String) : Option ImageSlotEntry :=
  bank.entries.find? (·.key == key)

/-- Lookup standalone `RasterImage` for `key` (used by `viewer` tier). -/
def peekImage? (bank : ImageTierBank) (key : String) : Option RasterImage :=
  (bank.peekEntry? key).map (·.image)

/-- Compute the exact `(sheetSrcRect, sheetGeneration)` in `ImageStore[0]` for thumbnail `key`
aspect-cropped to destination `(dstW, dstH)`! -/
def peekSheetCrop? (bank : ImageTierBank) (key : String) (dstW dstH : Nat) : Option (Rect × Nat) := do
  let e ← bank.peekEntry? key
  if e.sheetRect.w ≤ 0 || e.sheetRect.h ≤ 0 then none
  else
    let localCrop := aspectCropSrc e.sheetRect.w.toNat e.sheetRect.h.toNat dstW dstH
    let shifted : Rect := {
      x := e.sheetRect.x + localCrop.x
      y := e.sheetRect.y + localCrop.y
      w := localCrop.w
      h := localCrop.h
    }
    some (shifted, bank.nextGeneration - 1)

/-- Touch `key` on access, advancing its `lastUsedTick`. -/
def touch (bank : ImageTierBank) (key : String) : ImageTierBank :=
  match bank.entries.findIdx? (·.key == key) with
  | none => bank
  | some idx =>
    let t := bank.tick + 1
    let e := bank.entries[idx]!
    { bank with tick := t, entries := bank.entries.set! idx { e with lastUsedTick := t } }

/-- Place `rawImg` at `key` without bumping the generation: one sheet blit and one dirty cell.
`put` and `putBatch` own the generation counter. -/
private def place (bank : ImageTierBank) (key : String) (rawImg : RasterImage) :
    ImageTierBank × Nat :=
  let t := bank.tick + 1
  let tagged : RasterImage := { rawImg with generation := bank.nextGeneration }
  let commit (sheet : ByteArray) (sRect : Rect) (entries : Array ImageSlotEntry) (slot : Nat) :=
    let dirty :=
      if bank.sheetUploaded && sRect.w > 0 && sRect.h > 0 then bank.pendingDirty.push sRect
      else #[]
    ({ bank with sheetRgba := sheet, tick := t, pendingDirty := dirty, entries := entries }, slot)
  if let some idx := bank.entries.findIdx? (·.key == key) then
    let e := bank.entries[idx]!
    let (sheet', sRect) := bank.blitIntoSheetCell e.slot tagged
    commit sheet' sRect (bank.entries.set! idx { e with image := tagged, sheetRect := sRect, lastUsedTick := t }) e.slot
  else if bank.entries.size < bank.capacity then
    let slot := bank.entries.size
    let (sheet', sRect) := bank.blitIntoSheetCell slot tagged
    let fresh : ImageSlotEntry := { key, slot, image := tagged, sheetRect := sRect, lastUsedTick := t }
    commit sheet' sRect (bank.entries.push fresh) slot
  else
    let victimIdx : Nat := Id.run do
      let mut bestIdx := 0
      let mut bestTick := bank.entries[0]!.lastUsedTick
      for i in [1:bank.entries.size] do
        let cur := bank.entries[i]!.lastUsedTick
        if cur < bestTick then
          bestIdx := i
          bestTick := cur
      return bestIdx
    let reusedSlot := bank.entries[victimIdx]!.slot
    let (sheet', sRect) := bank.blitIntoSheetCell reusedSlot tagged
    let fresh : ImageSlotEntry := { key, slot := reusedSlot, image := tagged, sheetRect := sRect, lastUsedTick := t }
    commit sheet' sRect (bank.entries.set! victimIdx fresh) reusedSlot

/-- Insert or replace `key` with `rawImg`, packing into the Slot-0 Thumbnail Sheet when `packSheet = true`,
and evicting the least-recently-used slot atomically when at capacity. -/
def put (bank : ImageTierBank) (key : String) (rawImg : RasterImage) : ImageTierBank × Nat :=
  let (b, slot) := bank.place key rawImg
  ({ b with nextGeneration := bank.nextGeneration + 1 }, slot)

/-- Insert or replace every `(key, image)` with one generation bump, recording every rewritten cell in
`pendingDirty` so the GPU uploads only those rectangles. -/
def putBatch (bank : ImageTierBank) (items : Array (String × RasterImage)) : ImageTierBank := Id.run do
  if items.isEmpty then return bank
  let mut b := bank
  for (key, img) in items do
    let (b', _) := b.place key img
    b := b'
  let gen := bank.nextGeneration
  let entries := b.entries.map fun e => { e with image := { e.image with generation := gen } }
  return { b with entries := entries, nextGeneration := gen + 1 }

/-- Materialize the packed Slot-0 Thumbnail Sheet `RasterImage`, attaching the dirty cells so the GPU
uploads only those rectangles (empty on the first materialization, which uploads the whole sheet). -/
def toSheetRasterImage (bank : ImageTierBank) : RasterImage :=
  if !bank.packSheet || bank.entries.isEmpty then
    { width := 0, height := 0, rgba := ByteArray.empty, generation := 0 }
  else
    { width := bank.sheetWidth
      height := bank.sheetHeight
      rgba := bank.sheetRgba
      generation := max 1 (bank.nextGeneration - 1)
      dirtyRects := if bank.sheetUploaded then bank.pendingDirty else #[] }

/-- Drop the dirty cells `toSheetRasterImage` just handed to the GPU, so the next update starts fresh. -/
def clearDirty (bank : ImageTierBank) : ImageTierBank :=
  { bank with pendingDirty := #[], sheetUploaded := true }

end ImageTierBank

/-- 2-tier `ImageBank`:
- `thumbs`: packed Slot-0 Thumbnail Sheet (`64..96` thumbnails drawn in one Vulkan 1.3 instanced batch).
- `viewers`: standalone full-resolution `RasterImage` LRU cache (`8` high-res Lightbox frames). -/
structure TwoTierImageBank where
  thumbs : ImageTierBank
  viewers : ImageTierBank
  deriving Inhabited

namespace TwoTierImageBank

def create (thumbCap : Nat := 64) (viewerCap : Nat := 8) (thumbCellPx : Nat := 256) : TwoTierImageBank :=
  { thumbs := ImageTierBank.create (max 1 thumbCap) (packSheet := true) (cellSizePx := thumbCellPx)
    viewers := ImageTierBank.create (max 1 viewerCap) (packSheet := false) }

def hasThumb (b : TwoTierImageBank) (key : String) : Bool :=
  (b.thumbs.peekEntry? key).isSome

def hasViewer (b : TwoTierImageBank) (key : String) : Bool :=
  (b.viewers.peekEntry? key).isSome

def putThumb (b : TwoTierImageBank) (key : String) (img : RasterImage) : TwoTierImageBank × Nat :=
  let (thumbs', slot) := b.thumbs.put key img
  ({ b with thumbs := thumbs' }, slot)

/-- Insert every thumbnail with one sheet update and one generation bump (`ImageTierBank.putBatch`). -/
def putThumbsBatch (b : TwoTierImageBank) (items : Array (String × RasterImage)) : TwoTierImageBank :=
  { b with thumbs := b.thumbs.putBatch items }

def putViewer (b : TwoTierImageBank) (key : String) (img : RasterImage) : TwoTierImageBank × Nat :=
  let (viewers', slot) := b.viewers.put key img
  ({ b with viewers := viewers' }, slot)

/-- Build the 1-element `ImageStore` (`#[slot0Image]`) for `LeanUI.Runtime` / `Vulkan`, and the bank
with its sheet dirty rects consumed:
- When `activeViewerKey? = some k` and `k` is in `viewers` (or falls back to `thumbs`), binds that
  photo at `ImageStore[0]` (offsetting `generation` by `0x100000` so Vulkan immediately re-uploads
  on grid ↔ Lightbox transitions).
- Otherwise binds the packed Slot-0 Thumbnail Sheet so every visible grid tile renders on GPU! -/
def takeImageStore (b : TwoTierImageBank) (activeViewerKey? : Option String := none) :
    ImageStore × TwoTierImageBank :=
  match activeViewerKey? with
  | some k =>
    match b.viewers.peekImage? k with
    | some vImg => (#[ { vImg with generation := vImg.generation + 0x100000 } ], b)
    | none =>
      match b.thumbs.peekImage? k with
      | some tImg => (#[ { tImg with generation := tImg.generation + 0x200000 } ], b)
      | none => (#[b.thumbs.toSheetRasterImage], { b with thumbs := b.thumbs.clearDirty })
  | none =>
    let sheet := b.thumbs.toSheetRasterImage
    if sheet.width == 0 then (#[], b)
    else (#[sheet], { b with thumbs := b.thumbs.clearDirty })

/-- The `ImageStore` half of `takeImageStore`. Existing callers (`folio-photos`, `GoldenDemo`)
only need the store and ignore the bank with its dirty rects consumed. -/
def toImageStore (b : TwoTierImageBank) (activeViewerKey? : Option String := none) : ImageStore :=
  (b.takeImageStore activeViewerKey?).1

end TwoTierImageBank

/-! ## Shared `VirtualGrid` / `VirtualList` window helpers -/

/-- Smallest index `i` with `bottoms[i] ≥ topY`, or `bottoms.size` when every bottom sits above `topY`.
`bottoms` must be nondecreasing. `Array.getD` / `Array.size` are O(1), so the search is O(log N)
and Fuji and Folio share one first-visible search. -/
def firstVisibleByBottom (bottoms : Array Int) (topY : Int) : Nat :=
  let rec go (fuel lo hi : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if bottoms.getD mid 0 >= topY then go fuel lo mid
        else go fuel (mid + 1) hi
      else lo
  go (bottoms.size + 1) 0 bottoms.size

/-- Direction-weighted look window `(lookTop, lookBot)` around `[scrollPx, scrollPx + viewH]`.
Scrolling up spends `leadPx` above the viewport and `trailPx` below it; scrolling down swaps them. -/
def directionalPrefetchWindow (scrollPx viewH : Int) (scrollingUp : Bool)
    (leadPx : Int := 520) (trailPx : Int := 140) : Int × Int :=
  if scrollingUp then (scrollPx - leadPx, scrollPx + viewH + trailPx)
  else (scrollPx - trailPx, scrollPx + viewH + leadPx)

/-- Visible row slice `[first, last)` whose prefix span meets `[scrollPx - overscan, scrollPx + viewH + overscan)`.
`prefixSums` is nondecreasing: one entry per row start plus the total height (`size = rowCount + 1`).
Row `i` spans `[prefixSums[i], prefixSums[i+1])` and meets `[winTop, winBot)` iff
`prefixSums[i+1] > winTop` and `prefixSums[i] < winBot`. The first index is therefore
`k - 1`, where `k` is the least prefix **strictly above** `winTop` — searching from index 0
for `prefixSums[i] > winTop` skips row 0 whenever `prefixSums[0] = winTop`.
An empty window (`winBot ≤ winTop`), including a zero-height view parked mid-row, is `(0, 0)`.
Indexing `Array` keeps each probe O(1), so the two searches are O(log N). -/
def visibleRowRange (prefixSums : Array Nat) (scrollPx viewH overscanPx : Nat) : Nat × Nat :=
  let winTop := scrollPx - min scrollPx overscanPx
  let winBot := scrollPx + viewH + overscanPx
  if prefixSums.size ≤ 1 || winBot ≤ winTop then (0, 0)
  else
    let n := prefixSums.size - 1
    -- smallest `i ∈ [0, n]` with `ps[i] ≥ winBot`, or `n` when every prefix is `< winBot`
    let last := firstPast (prefixSums.size + 1) prefixSums 0 n (winBot - 1)
    -- smallest `k ∈ [1, n+1]` with `ps[k] > winTop` (`ps` past the end is `0`, so `k = n+1` when none)
    let k := firstPast (prefixSums.size + 1) prefixSums 1 (n + 1) winTop
    let first := min last (k - 1)
    (first, last)
where
  firstPast (fuel : Nat) (ps : Array Nat) (lo hi bound : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo < hi then
        let mid := (lo + hi) / 2
        if ps.getD mid 0 <= bound then firstPast fuel ps (mid + 1) hi bound
        else firstPast fuel ps lo mid bound
      else lo

/-- Row whose half-open prefix span contains `yPx`, or `none` when `yPx` is before the first
prefix or at/past the last one. `prefixSums` is nondecreasing. `Array.getD` keeps the search O(log N). -/
def hitRowAtY (prefixSums : Array Nat) (yPx : Nat) : Option Nat :=
  if prefixSums.size ≤ 1 || yPx < prefixSums.getD 0 0 ||
      yPx >= prefixSums.getD (prefixSums.size - 1) 0 then none
  else
    some (go (prefixSums.size + 1) prefixSums yPx 0 (prefixSums.size - 1))
where
  go (fuel : Nat) (ps : Array Nat) (y lo hi : Nat) : Nat :=
    match fuel with
    | 0 => lo
    | fuel + 1 =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        if ps.getD mid 0 <= y then go fuel ps y mid hi else go fuel ps y lo mid
      else lo

/-- Compute directional neighbor prefetch keys around visible index slice `[firstVis..lastVis]`. -/
def directionalPrefetchKeys (keys : Array String) (isLoaded : String → Bool)
    (firstVis lastVis : Nat) (scrollDy : Int) (aheadCount : Nat := 18) (behindCount : Nat := 6) :
    Array String := Id.run do
  let n := keys.size
  if n == 0 then return #[]
  let mut out : Array String := #[]
  let pushIfMissing (acc : Array String) (idx : Nat) : Array String :=
    match keys[idx]? with
    | some k => if !isLoaded k && !acc.contains k then acc.push k else acc
    | none => acc
  if scrollDy ≥ 0 then
    for d in [1 : aheadCount + 1] do
      let idx := lastVis + d
      if idx < n then out := pushIfMissing out idx
    for d in [1 : behindCount + 1] do
      if firstVis ≥ d then out := pushIfMissing out (firstVis - d)
  else
    for d in [1 : aheadCount + 1] do
      if firstVis ≥ d then out := pushIfMissing out (firstVis - d)
    for d in [1 : behindCount + 1] do
      let idx := lastVis + d
      if idx < n then out := pushIfMissing out idx
  return out

/-! ## Aspect-Preserving `VirtualMasonryGrid` -/

/-- Metadata for one media tile in `VirtualMasonryGrid`. -/
structure MediaTile where
  id : String
  title : String := ""
  subtitle : String := ""
  badge : String := ""
  aspectW : Nat := 3
  aspectH : Nat := 2
  favorite : Bool := false
  synced : Bool := false
  placeholderColor : Color := 0x26282CFF
  deriving Repr, BEq, Inhabited

/-- Computed layout box for one tile in logical pixels (content-space coordinates). -/
structure ComputedTile where
  index : Nat
  id : String
  rect : Rect
  column : Nat
  deriving Repr, BEq, Inhabited

/-- Grid layout configuration (supports true shortest-column masonry OR uniform aspect ratio). -/
structure MasonryConfig where
  targetColWidthPx : Nat := 210
  minCols : Nat := 2
  maxCols : Nat := 8
  gapPx : Nat := 10
  padPx : Nat := 14
  cornerRadiusPx : Nat := 6
  preserveAspect : Bool := true
  uniformAspectNum : Nat := 3
  uniformAspectDen : Nat := 2
  overscanPx : Nat := 260
  deriving DecidableEq, Repr, Inhabited

/-- Compute column count and exact column width (`logical px`) for `availWidthPx`. -/
def computeColumns (cfg : MasonryConfig) (availWidthPx : Nat) : Nat × Nat :=
  let innerW := availWidthPx - min availWidthPx (2 * cfg.padPx)
  let target := max 80 cfg.targetColWidthPx
  let rawCols := (innerW + cfg.gapPx) / (target + cfg.gapPx)
  let cols := max (max 1 cfg.minCols) (min cfg.maxCols rawCols)
  let totalGaps := (cols - 1) * cfg.gapPx
  let colW := max 48 ((innerW - min innerW totalGaps) / cols)
  (cols, colW)

/-- Compute deterministic content-space tile rectangles and total content height (`logical px`). -/
def layoutMasonry (cfg : MasonryConfig) (availWidthPx : Nat) (tiles : Array MediaTile) :
    Array ComputedTile × Nat × Nat := Id.run do
  let (cols, colW) := computeColumns cfg availWidthPx
  if tiles.isEmpty then
    return (#[], 2 * cfg.padPx, cols)
  let mut colHeights := Array.replicate cols cfg.padPx
  let mut out : Array ComputedTile := Array.mkEmpty tiles.size
  for i in [:tiles.size] do
    let tile := tiles[i]!
    let mut bestCol := 0
    let mut bestY := colHeights[0]!
    for c in [1:cols] do
      let cy := colHeights[c]!
      if cy < bestY then
        bestCol := c
        bestY := cy
    let (aw, ah) :=
      if cfg.preserveAspect && tile.aspectW > 0 && tile.aspectH > 0 then
        (tile.aspectW, tile.aspectH)
      else
        (max 1 cfg.uniformAspectNum, max 1 cfg.uniformAspectDen)
    let rawH := (colW * ah) / max 1 aw
    let clampedH := max (colW * 55 / 100) (min (colW * 155 / 100) rawH)
    let x := cfg.padPx + bestCol * (colW + cfg.gapPx)
    let r : Rect := ⟨(x : Int), (bestY : Int), (colW : Int), (clampedH : Int)⟩
    out := out.push { index := i, id := tile.id, rect := r, column := bestCol }
    colHeights := colHeights.set! bestCol (bestY + clampedH + cfg.gapPx)
  let maxBottom := colHeights.foldl max cfg.padPx
  let totalH := (maxBottom - min maxBottom cfg.gapPx) + cfg.padPx
  return (out, totalH, cols)

/-- Hit-test logical viewport coordinates `(lx, ly)` (relative to grid origin, with `scrollYPx` applied). -/
def hitTileAt (computed : Array ComputedTile) (scrollYPx : Nat) (lx ly : Int) : Option ComputedTile :=
  let contentY := ly + (scrollYPx : Int)
  computed.find? fun ct => ct.rect.contains lx contentY

/-- Visible slice `(visibleTiles, firstIdx, lastIdx)` intersecting `[scrollYPx - overscan .. scrollYPx + viewportHPx + overscan]`. -/
def visibleMasonryTiles (cfg : MasonryConfig) (computed : Array ComputedTile)
    (scrollYPx viewportHPx : Nat) : Array ComputedTile × Nat × Nat := Id.run do
  let minY : Int := (scrollYPx : Int) - (cfg.overscanPx : Int)
  let maxY : Int := (scrollYPx : Int) + (viewportHPx : Int) + (cfg.overscanPx : Int)
  let mut vis : Array ComputedTile := #[]
  let mut firstIdx : Nat := computed.size
  let mut lastIdx : Nat := 0
  for ct in computed do
    if ct.rect.bottom ≥ minY && ct.rect.y ≤ maxY then
      vis := vis.push ct
      if ct.index < firstIdx then firstIdx := ct.index
      if ct.index > lastIdx then lastIdx := ct.index
  if vis.isEmpty then return (#[], 0, 0)
  return (vis, firstIdx, lastIdx)

/-- Emit GPU `Scene` primitives for the visible masonry tiles inside `gridViewportDev` (device pixels),
sampling every loaded thumbnail from the packed Slot-0 Thumbnail Sheet (`Prim.image 0`) so all
visible thumbnails render on Vulkan 1.3 GPU and CPU in a single instanced batch! -/
def emitMasonryGridPrims (scale120 : Nat) (theme : LeanUI.Theme) (cfg : MasonryConfig)
    (gridOriginLogX gridOriginLogY : Int) (gridWidthLogPx gridHeightLogPx scrollYPx : Nat)
    (tiles : Array MediaTile) (computed : Array ComputedTile)
    (sel : SelectionState String) (hoveredId : Option String)
    (thumbBank : ImageTierBank) : Array Prim := Id.run do
  let toDev (v : Int) : Int := (v * (scale120 : Int)) / 120
  let toDevNat (v : Nat) : Nat := (v * scale120) / 120
  let pal := theme.palette
  let vpDev : Rect := ⟨toDev gridOriginLogX, toDev gridOriginLogY,
                       (toDevNat gridWidthLogPx : Int), (toDevNat gridHeightLogPx : Int)⟩
  let (vis, _, _) := visibleMasonryTiles cfg computed scrollYPx gridHeightLogPx
  let mut prims : Array Prim := #[.clipPush vpDev]
  let radDev := max 2 (toDevNat cfg.cornerRadiusPx)
  let b1 := max 1 (toDevNat 1)
  let b2 := max 2 (toDevNat 2)
  let multiMode := sel.count > 1
  for ct in vis do
    if let some tile := tiles[ct.index]? then
      let lx := gridOriginLogX + ct.rect.x
      let ly := gridOriginLogY + ct.rect.y - (scrollYPx : Int)
      let dstDev : Rect := ⟨toDev lx, toDev ly, toDev ct.rect.w, toDev ct.rect.h⟩
      let isSel := sel.isSelected tile.id
      let isPrim := sel.primary == some tile.id
      let isHov := hoveredId == some tile.id
      -- 1. Tile body (`Prim.image 0` sampling the packed Slot-0 Thumbnail Sheet!)
      match thumbBank.peekSheetCrop? tile.id dstDev.w.toNat dstDev.h.toNat with
      | some (sheetCrop, sheetGen) =>
        prims := prims.push (.image 0 sheetCrop dstDev radDev sheetGen)
      | none =>
        let baseCol := tile.placeholderColor
        let topBand : Color :=
          if theme.isDark then baseCol
          else
            let r := min 242 (((baseCol.toNat / 0x1000000) % 256) + 168)
            let g := min 240 (((baseCol.toNat / 0x10000) % 256) + 166)
            let b := min 236 (((baseCol.toNat / 0x100) % 256) + 162)
            ((r * 0x1000000 + g * 0x10000 + b * 0x100 + 255)).toUInt32
        let botBand : Color :=
          if theme.isDark then withAlpha pal.surface 0xFF else 0xE6E4DDFF
        prims := prims.push (.linear dstDev topBand botBand 145 radDev)
      -- 2. Subtle bottom vignette strip when favorite/badge/selection metadata is shown
      if tile.favorite || !tile.badge.isEmpty || isSel || isHov then
        let stripH := toDev 26
        if dstDev.h > stripH * 2 then
          let stripRect : Rect := ⟨dstDev.x, dstDev.bottom - stripH, dstDev.w, stripH⟩
          prims := prims.push (.linear stripRect 0x00000000 0x00000078 180 radDev)
      -- 3. Crisp 1px border, or 2px state accent ring when selected
      if isSel then
        let ringCol := if isPrim then pal.accent else withAlpha pal.accent 0xD8
        prims := prims.push (.rrect dstDev 0x00000000 (radDev, radDev, radDev, radDev)
          (b2, b2, b2, b2) ringCol)
        let chkSz := toDev 18
        let chkPad := toDev 7
        let chkRect : Rect := ⟨dstDev.x + chkPad, dstDev.y + chkPad, chkSz, chkSz⟩
        let chkRad := (chkSz / 2).toNat
        prims := prims.push (.quad chkRect pal.accent chkRad b1 0xFFFFFFFF)
        let pipSz := max 4 (toDev 6)
        let pipOff := (chkSz - pipSz) / 2
        prims := prims.push (.quad ⟨chkRect.x + pipOff, chkRect.y + pipOff, pipSz, pipSz⟩
          0xFFFFFFFF (pipSz / 2).toNat 0 0)
      else if isHov || multiMode then
        let hovCol := if theme.isDark then 0xFFFFFF38 else 0x1010102E
        prims := prims.push (.rrect dstDev 0x00000000 (radDev, radDev, radDev, radDev)
          (b1, b1, b1, b1) hovCol)
        if multiMode || isHov then
          let chkSz := toDev 18
          let chkPad := toDev 7
          let chkRect : Rect := ⟨dstDev.x + chkPad, dstDev.y + chkPad, chkSz, chkSz⟩
          prims := prims.push (.quad chkRect 0x00000055 (chkSz / 2).toNat b1 0xFFFFFFAA)
      else
        prims := prims.push (.rrect dstDev 0x00000000 (radDev, radDev, radDev, radDev)
          (b1, b1, b1, b1) (if theme.isDark then 0xFFFFFF14 else 0x00000012))
      -- 4. Favorite indicator dot (top-right rose accent when favorited)
      if tile.favorite then
        let dotSz := toDev 8
        let dotPad := toDev 9
        prims := prims.push (.quad ⟨dstDev.right - dotPad - dotSz, dstDev.y + dotPad, dotSz, dotSz⟩
          0xE53955FF (dotSz / 2).toNat b1 0xFFFFFFCC)
  prims := prims.push .clipPop
  return prims

end LeanUI.Kit.Media
