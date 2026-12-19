import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
import LeanUI.Kit.Selection
/-!
# LeanUI.Kit.SidebarTree — Frosted `220px` Sidebar with Curved Tree Rails, Spinners & Inline Rename (`0` FFI)

Implements the canonical Dec 2026 Orb Desktop sidebar chrome (`orb/src/styles.css` + `OrbDesktop.Chrome`):
- **Default `220px` width** (`resizable 160..420px` via `AppShell`), frosted `#121313` @ `78%` (`0xC7`)
  Dark / `#F6F6F4` @ `86%` (`0xDB`) Light background over compositor Kawase blur.
- **Aligned `35px` topbar** (`sidebar` toggle + optional `back`, `forward`, `search`, and `new` buttons,
  each `26×26` with `14px` vector icons).
- **`30px` frosted rows with `9px` radius** (`10px` on top-level nav & `32px` footer rows), subtle
  `selectedBg` (`0x16` Dark / `0x11` Light alpha over `textPrimary`) and `hoverBg` (`0x10` / `0x0C`).
- **Curved `.treeDecoration` hierarchy rails** (`#2C2C2C` Dark / `#C6C5BE` Light), 60-step smooth
  live spinner, HarfBuzz-measured tabular count pills, hover `+` action button, `SelectionState`
  multi-selection + `0x70` Cut dimming, and native in-place `InlineRenameState` (`1px` `borderStrong`,
  zero outer halo, replacing browser `window.prompt()`).
-/
namespace LeanUI.Kit.SidebarTree

open LeanUI
open LeanUI.Kit
open LeanUI.Kit.Theme
open LeanUI.Kit.Icons

/-- Reserved hit-region IDs for standard `35px` sidebar topbar buttons. -/
def topbarToggleHitId : Nat := 810001
def topbarBackHitId : Nat := 810002
def topbarForwardHitId : Nat := 810003
def topbarSearchHitId : Nat := 810004
def topbarNewHitId : Nat := 810005

/-- Base hit-region offset for a row's trailing `+` button (`rowPlusHitBase + widgetId`). -/
def rowPlusHitBase : Nat := 820000

/-- Base hit-region offset for a row's disclosure pill (`rowDisclosureHitBase + widgetId`). -/
def rowDisclosureHitBase : Nat := 830000

/-- Focusable text-input entity ID for an active in-place `InlineRenameState` editor (`isTextInputEntity`). -/
def inlineRenameHitId : Nat := 810098

/-- Scroll viewport entity ID for the sidebar roster. -/
def sidebarScrollId : Nat := 810099

/-- Role of a row inside `LeanUI.Kit.SidebarTree`. -/
inductive SidebarRowKind where
  | nav
  | sectionHeader
  | folder
  | item
  | footer
  deriving DecidableEq, Repr, Inhabited

/-- Declarative descriptor for one sidebar row (`nav`, `sectionHeader`, `folder`, `item`, or `footer`). -/
structure SidebarRow where
  widgetId : Nat
  id : String
  kind : SidebarRowKind := .item
  title : String
  icon : String := "file"
  depth : Nat := 0
  expanded : Bool := false
  expandable : Bool := false
  badge : Option Nat := none
  badgeText : String := ""
  shortcut : String := ""
  hasPlusAction : Bool := false
  isRunning : Bool := false
  statusDot : Option Color := none
  iconColor : Option Color := none
  isLastSibling : Bool := false
  hasVisibleChildren : Bool := false
  ancestorRails : List Nat := []
  deriving Repr, BEq, Inhabited

/-- Compute `isLastSibling`, `hasVisibleChildren`, and `ancestorRails` automatically from `depth`
across a pre-order flattened row list so callers need only supply `depth`! -/
def annotateTreeRails (rows : Array SidebarRow) : Array SidebarRow := Id.run do
  let n := rows.size
  let mut out : Array SidebarRow := Array.mkEmpty n
  for i in [:n] do
    let r := rows[i]!
    let isTreeItem := r.kind == .folder || r.kind == .item
    if !isTreeItem || r.depth == 0 then
      let hasKids :=
        if i + 1 < n then
          let nxt := rows[i + 1]!
          (nxt.kind == .folder || nxt.kind == .item) && nxt.depth == r.depth + 1
        else false
      out := out.push { r with isLastSibling := false, hasVisibleChildren := hasKids, ancestorRails := [] }
    else
      -- Has visible children iff immediate successor has `depth == r.depth + 1`
      let hasKids :=
        if i + 1 < n then
          let nxt := rows[i + 1]!
          (nxt.kind == .folder || nxt.kind == .item) && nxt.depth == r.depth + 1
        else false
      -- Is last sibling at `r.depth` iff no later row before leaving parent (`depth < r.depth`) has `depth == r.depth`
      let hasLaterAtDepth (targetDepth : Nat) : Bool := Id.run do
        let mut j := i + 1
        while j < n do
          let rj := rows[j]!
          if rj.kind != .folder && rj.kind != .item then
            return false
          if rj.depth < targetDepth then
            return false
          if rj.depth == targetDepth then
            return true
          j := j + 1
        return false
      let isLast := !(hasLaterAtDepth r.depth)
      -- Ancestor rails: offsets `k ≥ 1` where depth `r.depth - k` (`≥ 1`) still has a later sibling
      let mut rails : List Nat := []
      for k in [1 : r.depth] do
        let ancDepth := r.depth - k
        if ancDepth ≥ 1 && hasLaterAtDepth ancDepth then
          rails := rails ++ [k]
      out := out.push { r with
        isLastSibling := isLast
        hasVisibleChildren := hasKids
        ancestorRails := rails }
  return out

/-! ## Native In-Place `InlineRenameState` (Replaces `window.prompt()`) -/

/-- Active single-line in-place rename editor over a sidebar row. -/
structure InlineRenameState where
  rowId : String
  original : String
  text : String
  cursor : Nat
  selectAll : Bool := true
  preedit : String := ""
  imeCaret : ImeCaret := {}
  deriving Repr, BEq, Inhabited

namespace InlineRenameState

def start (rowId currentTitle : String) : InlineRenameState :=
  { rowId
    original := currentTitle
    text := currentTitle
    cursor := currentTitle.length
    selectAll := true
    preedit := "" }

/-- Normalize pasted / IME single-line input by converting `\r\n`, `\r`, `\n`, and `\t` to `' '`
while stripping remaining C0 control bytes (`< 0x20`) and `DEL` (`0x7f`, `W10-1`/`W10-3`). -/
def normalizeSingleLineChars : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '\r' then
      match rest with
      | d :: _ =>
        if d == '\n' then normalizeSingleLineChars rest
        else ' ' :: normalizeSingleLineChars rest
      | [] => [' ']
    else if c == '\n' || c == '\t' then
      ' ' :: normalizeSingleLineChars rest
    else if c.toNat ≥ 0x20 && c.toNat != 0x7f then
      c :: normalizeSingleLineChars rest
    else
      normalizeSingleLineChars rest

/-- Number of complete leading Unicode scalars covered by a Wayland UTF-8 byte count (`W10-1`). -/
def coveredUtf8Scalars (bytes : Nat) : List Char → Nat
  | [] => 0
  | c :: rest =>
    let sz := c.utf8Size
    if bytes < sz then 0
    else if bytes == sz then 1
    else 1 + coveredUtf8Scalars (bytes - sz) rest

/-- Cap `clean` scalars to fit within `cap - existingLen` remaining capacity while snapping
truncation to a UAX #29 grapheme boundary whenever one exists above `0` (falling back to `rem` on a
single >`rem`-scalar zalgo cluster so pastes never collapse to `""`, and returning `[]` when
`existingLen ≥ cap` so pre-existing committed scalars are never deleted; `W10-1`/`W10-3` Quorum `F1`/`F2` cure). -/
def capSingleLineChars (cap existingLen : Nat) (clean : List Char) : List Char :=
  if existingLen ≥ cap then []
  else
    let rem := cap - existingLen
    let cleanArr := clean.toArray
    if cleanArr.size ≤ rem then clean
    else
      let snapped := snapToGraphemeStart cleanArr rem
      let keep := if snapped == 0 then rem else snapped
      clean.take keep

def insertText (ir : InlineRenameState) (raw : String) : InlineRenameState :=
  let clean := normalizeSingleLineChars raw.toList
  if clean.isEmpty then { ir with preedit := "", imeCaret := {} }
  else if ir.selectAll then
    let capped := capSingleLineChars 200 0 clean
    { ir with
      text := String.ofList capped
      cursor := capped.length
      selectAll := false
      preedit := ""
      imeCaret := {} }
  else
    let cs := ir.text.toList
    let ins := capSingleLineChars 200 cs.length clean
    if ins.isEmpty then { ir with preedit := "", imeCaret := {} }
    else
      let cur := min ir.cursor cs.length
      let merged := cs.take cur ++ ins ++ cs.drop cur
      let mergedArr := merged.toArray
      let nextCur := snapToGraphemeEnd mergedArr (min merged.length (cur + ins.length))
      { ir with
        text := String.ofList merged
        cursor := nextCur
        selectAll := false
        preedit := ""
        imeCaret := {} }

def setPreedit (ir : InlineRenameState) (pre : String) : InlineRenameState :=
  let norm := String.ofList (normalizeSingleLineChars pre.toList)
  { ir with preedit := norm, imeCaret := {} }

/-- Set the preedit and place `imeCaret` from raw Wayland `cursor_begin` / `cursor_end` UTF-8 byte offsets. -/
def setPreeditWithCaret (ir : InlineRenameState) (pre : String) (cb ce : Int) : InlineRenameState :=
  let (norm, caret) := ImeCaret.fromRawPreedit (fun s => String.ofList (normalizeSingleLineChars s.toList)) pre cb ce
  { ir with preedit := norm, imeCaret := caret }

/-- Apply an atomic Wayland `zwp_text_input_v3` `done` batch in protocol order (`delete_surrounding_text`
in UTF-8 bytes snapped to UAX #29 grapheme boundaries -> `commit_string` -> `preedit_string`),
replacing any active `selectAll` selection on non-empty commit or preedit (`W10-1`/`W10-3`). -/
def applyImeBatch (ir : InlineRenameState) (delBefore delAfter : Nat)
    (commitStr preeditStr : String) : InlineRenameState :=
  let base : InlineRenameState :=
    if delBefore == 0 && delAfter == 0 then
      if !commitStr.isEmpty then ir.insertText commitStr
      else if ir.selectAll && !preeditStr.isEmpty then
        { ir with text := "", cursor := 0, selectAll := false, preedit := "", imeCaret := {} }
      else ir
    else
      let cs := ir.text.toList
      let arr := cs.toArray
      let cur := snapToGraphemeStart arr (min ir.cursor arr.size)
      let (lo, hi) :=
        if ir.selectAll then (0, arr.size)
        else
          let nBefore := coveredUtf8Scalars delBefore (cs.take cur).reverse
          let nAfter := coveredUtf8Scalars delAfter (cs.drop cur)
          (snapToGraphemeStart arr (cur - nBefore),
            snapToGraphemeEnd arr (min arr.size (cur + nAfter)))
      let spliced : InlineRenameState := {
        ir with
        text := String.ofList (cs.take lo ++ cs.drop hi)
        cursor := lo
        selectAll := false
        preedit := ""
        imeCaret := {}
      }
      if commitStr.isEmpty then spliced else spliced.insertText commitStr
  base.setPreedit preeditStr

/-- Apply an IME `done` batch, then place `imeCaret` from the raw preedit's Wayland UTF-8 cursor bytes. -/
def applyImeBatchWithCaret (ir : InlineRenameState) (delBefore delAfter : Nat)
    (commitStr preeditStr : String) (cb ce : Int) : InlineRenameState :=
  let next := ir.applyImeBatch delBefore delAfter commitStr preeditStr
  let (_, caret) := ImeCaret.fromRawPreedit (fun s => String.ofList (normalizeSingleLineChars s.toList)) preeditStr cb ce
  { next with imeCaret := if next.preedit.isEmpty then {} else caret }

/-- Proportional `SubPx` (`1/64` px) advance estimate per base scalar for `IBM Plex Sans 13px`
fallback hit-testing when HarfBuzz-shaped `stops` are not supplied (`W7-3` cure). -/
@[inline] def estimateRenameCharSub (c : Char) (avgCharPx : Nat := 7) : SubPx :=
  let scale := max 1 avgCharPx
  if c == 'i' || c == 'l' || c == 'I' || c == '1' || c == '!' || c == '.' ||
      c == ',' || c == ':' || c == ';' || c == '|' || c == '\'' || c == '`' || c == ' ' then
    (scale * 208) / 7
  else if c == 'j' || c == 'f' || c == 't' || c == 'r' || c == '(' || c == ')' ||
      c == '[' || c == ']' || c == '{' || c == '}' || c == '-' then
    (scale * 288) / 7
  else if c == 'W' || c == 'M' then
    (scale * 736) / 7
  else if c == 'w' || c == 'm' || c == '@' || c == '%' then
    (scale * 640) / 7
  else if c.toNat ≥ 0x1100 then
    (scale * 1024) / 7
  else
    scale * subPerPx

/-- Build UAX #29 grapheme-aligned `(scalarIdx, xSub)` caret stops by structural recursion. -/
def renameGraphemeStopsAux (chars : Array Char) (avgCharPx : Nat) (idx curX : Nat) :
    Nat → List (Nat × SubPx)
  | 0 => [(min idx chars.size, curX)]
  | fuel + 1 =>
    if idx ≥ chars.size then [(chars.size, curX)]
    else
      let nxt := nextGraphemePos chars idx
      let adv := estimateRenameCharSub chars[idx]! avgCharPx
      if nxt ≤ idx then [(chars.size, curX)]
      else (idx, curX) :: renameGraphemeStopsAux chars avgCharPx nxt (curX + adv) fuel

/-- Select the stop `(scalarIdx, xSub)` nearest `targetSub` (ties at midpoint advance rightward via
`x > bestX`, and equal-`x` ties from zero-advance combining marks resolve forward via `s > bestIdx`, `W9-3a`),
snapping the result to a valid UAX #29 extended-grapheme boundary in `chars`. -/
def nearestRenameGraphemeStopAux (targetSub bestIdx bestX bestDist : Nat)
    (stops : List (Nat × SubPx)) : Nat :=
  match stops with
  | [] => bestIdx
  | (s, x) :: rest =>
    let dist := max x targetSub - min x targetSub
    let better :=
      dist < bestDist ||
      (dist == bestDist && (x > bestX || (x == bestX && s > bestIdx)))
    if better then
      nearestRenameGraphemeStopAux targetSub s x dist rest
    else
      nearestRenameGraphemeStopAux targetSub bestIdx bestX bestDist rest

/-- Position the `InlineRenameState` caret against pre-shaped `(scalarIdx, xSub)` stops
(snapping to a UAX #29 grapheme boundary in `ir.text` so multi-scalar clusters never split). -/
def clickAtStops (ir : InlineRenameState) (relXSub : Int) (stops : List (Nat × SubPx)) :
    InlineRenameState :=
  let chars := ir.text.toList.toArray
  let targetSub : Nat := (max 0 relXSub).toNat
  let rawIdx := match stops with
    | [] => 0
    | (s0, x0) :: rest =>
      let d0 := max x0 targetSub - min x0 targetSub
      nearestRenameGraphemeStopAux targetSub s0 x0 d0 rest
  { ir with cursor := snapToGraphemeStart chars rawIdx, selectAll := false }

/-- Default effective inner width (`SubPx`) of `buildInlineRenameField` for the canonical `220px`
`AppShell` sidebar at depth `0` (`innerW = 220 - 12 = 208`, `editorW = 208 - (10 + 8 + 16 + 8) = 166`,
minus `12px` field padding = `154px`, `W8-3a` quorum alignment). -/
def defaultRenameInnerWSub : SubPx := pxToSub 154

/-- Exact inner field width (`SubPx`) used by `buildInlineRenameField` for an outer `availW`
(`availW - 12px` when `availW > 12px`, else `24px`), shared between rendering and `clickAtPx` (`W8-3a`). -/
@[inline] def renameFieldInnerWSub (availW : SubPx) : SubPx :=
  if availW > pxToSub 12 then availW - pxToSub 12 else pxToSub 24

/-- Exact `editorW` (`availW`) allocated by `buildKitSidebarRow` for an in-place rename field at `depth`
inside `sidebarWidthPx` (`leadSize` defaults to `16px` icon/disclosure slot, `W8-3a`). -/
def sidebarRowRenameAvailWSub (sidebarWidthPx : Nat := 220) (depth : Nat := 0)
    (leadSizePx : Nat := 16) : SubPx :=
  let innerW := pxToSub (if sidebarWidthPx > 12 then sidebarWidthPx - 12 else 12)
  let padLeft := pxToSub 10 + depth * pxToSub 16
  let padRight := pxToSub 8
  let used := padLeft + padRight + pxToSub leadSizePx + pxToSub 8
  if innerW > used + pxToSub 32 then innerW - used else pxToSub 48

/-- Shared ellipsis advance (`SubPx`) reserved by `renameVisibleWindow` and anchored by `clickAtPx` (`W8-3b`). -/
@[inline] def renameEllipsisAdvanceSub (avgCharPx : Nat := 7) : SubPx :=
  estimateRenameCharSub '…' avgCharPx

/-- Step backward across UAX #29 grapheme clusters from `cur` until adding the next cluster's
proportional advance would exceed `budgetSub` (always admitting at least one cluster when `cur > 0`
and `budgetSub > 0` falls short of a single wide glyph, unless `budgetSub == 0`). -/
def renameWindowBackAux (chars : Array Char) (avgCharPx : Nat) (cur used budgetSub : SubPx)
    (admitted : Bool) : Nat → Nat × SubPx
  | 0 => (cur, used)
  | fuel + 1 =>
    if cur == 0 then (0, used)
    else
      let prev := prevGraphemePos chars cur
      if prev ≥ cur then (cur, used)
      else
        let adv := estimateRenameCharSub chars[prev]! avgCharPx
        if used + adv ≤ budgetSub || (!admitted && budgetSub > 0) then
          renameWindowBackAux chars avgCharPx prev (used + adv) budgetSub true fuel
        else
          (cur, used)

/-- Step forward across UAX #29 grapheme clusters from `cur` while `used + adv ≤ budgetSub`. -/
def renameWindowFwdAux (chars : Array Char) (avgCharPx : Nat) (cur used budgetSub : SubPx) :
    Nat → Nat
  | 0 => min cur chars.size
  | fuel + 1 =>
    if cur ≥ chars.size then chars.size
    else
      let nxt := nextGraphemePos chars cur
      if nxt ≤ cur then chars.size
      else
        let adv := estimateRenameCharSub chars[cur]! avgCharPx
        if used + adv ≤ budgetSub then
          renameWindowFwdAux chars avgCharPx nxt (used + adv) budgetSub fuel
        else
          cur

/-- Compute the UAX #29 grapheme-aligned visible scalar window `(winStart, winEnd, hasLeadingEllipsis)`
around `cursor` inside `innerWSub` (`W8-3` cure & `W8-3b/c` CJK-safe preedit reserve). -/
def renameVisibleWindow (chars : Array Char) (cursor : Nat) (innerWSub : SubPx)
    (preeditLen : Nat := 0) (avgCharPx : Nat := 7) : Nat × Nat × Bool :=
  let n := chars.size
  let cur := snapToGraphemeStart chars (min cursor n)
  if n == 0 then (0, 0, false)
  else
    let caretReserve : SubPx := pxToSub 4 + preeditLen * pxToSub 15
    let rawBudget : SubPx := if innerWSub > caretReserve then innerWSub - caretReserve else pxToSub 8
    let fullBudget : SubPx := max (pxToSub 8) ((rawBudget * 15) / 16)
    -- First check whether `[0, cur)` fits without a leading `"…"` indicator.
    let (s0, used0) := renameWindowBackAux chars avgCharPx cur 0 fullBudget false cur
    if s0 == 0 then
      let end0 := renameWindowFwdAux chars avgCharPx cur used0 fullBudget (n - cur)
      (0, end0, false)
    else
      let ellW : SubPx := renameEllipsisAdvanceSub avgCharPx
      let scrolledBudget : SubPx := if fullBudget > ellW then fullBudget - ellW else fullBudget / 2
      let (s1, used1) := renameWindowBackAux chars avgCharPx cur 0 scrolledBudget false cur
      let end1 := renameWindowFwdAux chars avgCharPx cur used1 scrolledBudget (n - cur)
      (s1, end1, s1 > 0)

/-- Outer horizontal field padding (`4px` with `selectAll` pill, `6px` in normal editing, `W9-3`). -/
@[inline] def renameOuterPadPx (selectAllPill : Bool) : Nat :=
  if selectAllPill then 4 else 6

/-- Inner horizontal `selectAll` pill padding (`2px` when active, `0px` otherwise, `W9-3`). -/
@[inline] def renamePillPadPx (selectAllPill : Bool) : Nat :=
  if selectAllPill then 2 else 0

/-- Left logical-pixel inset (`6px`) from the `buildInlineRenameField` outer border to glyph `0`,
invariant across both `selectAll` (`4px` outer padding + `2px` pill padding) and editing (`6px` outer padding, `W9-3`). -/
@[inline] def renameTextOriginPx (selectAllPill : Bool) : Nat :=
  renameOuterPadPx selectAllPill + renamePillPadPx selectAllPill

/-- Position the `InlineRenameState` caret by clicking at field-relative pixel `relXPx`
    (`Bug L6`, Wave 7 `W7-3`, Wave 8 `W8-3` & Wave 9 `W9-3` cure: UAX #29 grapheme-cluster-aligned
    proportional `SubPx` stops anchored at `renameTextOriginPx` and `renameVisibleWindow`). -/
def clickAtPx (ir : InlineRenameState) (relXPx : Int) (avgCharPx : Nat := 7)
    (innerWSub : SubPx := defaultRenameInnerWSub) : InlineRenameState :=
  let chars := ir.text.toList.toArray
  if chars.isEmpty then { ir with cursor := 0, selectAll := false }
  else
    let showPill := ir.selectAll && !ir.text.isEmpty && ir.preedit.isEmpty
    let (winStart, _, hasEll) :=
      if ir.selectAll && ir.preedit.isEmpty then (0, chars.size, false)
      else renameVisibleWindow chars ir.cursor innerWSub ir.preedit.length avgCharPx
    let baseX : SubPx := if hasEll then renameEllipsisAdvanceSub avgCharPx else 0
    let stops := renameGraphemeStopsAux chars avgCharPx winStart baseX (chars.size - winStart)
    let relSub : Int := (relXPx - Int.ofNat (renameTextOriginPx showPill)) * Int.ofNat subPerPx
    clickAtStops ir relSub stops

/-- Subdivide multi-grapheme ligature `innerStops` (e.g. `"->"`) proportionally across `adv`,
clamping to `cap` (`min chars.size winEnd`) and snapping every stop to a UAX #29 boundary (`W9-3`). -/
def expandLigatureInnerStopsAux (chars : Array Char) (cap runBase x0 adv m step : Nat)
    (inner : List Nat) : List (Nat × SubPx) :=
  match inner with
  | [] => []
  | s :: ss =>
    let bnd := snapToGraphemeStart chars (min cap (runBase + s))
    (bnd, x0 + (adv * step) / m) ::
      expandLigatureInnerStopsAux chars cap runBase x0 adv m (step + 1) ss

/-- Pair each glyph in `runs` with its additive base scalar offset: `0` when `r.editorStart.isSome`
(because `Kit.Shaper` and `Widgets.Composer` pre-shift `cluster` and `innerStops` by `editorStart`),
or the running `curStart` across unindexed (`editorStart = none`) runs (`W9-3` quorum `S1-1` cure). -/
def tagShapedRunsAux (curStart : Nat) (runs : List InlineRun) : List (Nat × ShapedGlyph) :=
  match runs with
  | [] => []
  | r :: rs =>
    let runBase := if r.editorStart.isSome then 0 else curStart
    let nextStart :=
      r.editorStart.getD curStart + r.effectiveScalarLen + (if r.hardBreakAfter then 1 else 0)
    r.glyphs.map (fun g => (runBase, g)) ++ tagShapedRunsAux nextStart rs

/-- Accumulate deduplicated UAX #29 grapheme-aligned `(scalarIdx, xSub)` caret stops from
`(runBase, ShapedGlyph)` pairs, clamping every stop to `min chars.size winEnd`, coalescing
multi-glyph clusters (such as zero-advance combining marks), and subdividing ligature `innerStops` (`W9-3`). -/
def stopsFromTaggedGlyphsAux (chars : Array Char) (winEnd : Nat) (curX : SubPx)
    (prevBnd : Option Nat) (tagged : List (Nat × ShapedGlyph)) : List (Nat × SubPx) :=
  let cap := min chars.size winEnd
  match tagged with
  | [] =>
    let endBnd := snapToGraphemeStart chars cap
    if prevBnd == some endBnd then [] else [(endBnd, curX)]
  | (runBase, g) :: rest =>
    let bndIdx := snapToGraphemeStart chars (min cap (runBase + g.cluster))
    let headStop := if prevBnd == some bndIdx then [] else [(bndIdx, curX)]
    let innerList :=
      if g.innerStops.isEmpty then []
      else expandLigatureInnerStopsAux chars cap runBase curX g.xAdvance (g.innerStops.length + 1) 1 g.innerStops
    let lastBnd := match innerList.reverse with
      | (b, _) :: _ => some b
      | [] => some bndIdx
    headStop ++ innerList ++
      stopsFromTaggedGlyphsAux chars winEnd (curX + g.xAdvance) lastBnd rest

/-- Build UAX #29 grapheme-aligned `(scalarIdx, xSub)` stops from shaped `InlineRun`s, honoring
both pre-shifted `InlineRun.editorStart` runs and unindexed run lists, ligature `innerStops`,
and upper window bound `winEnd` (`W9-3`). -/
def stopsFromShapedRuns (chars : Array Char) (winStart : Nat) (baseX : SubPx)
    (runs : List InlineRun) (winEnd : Option Nat := none) : List (Nat × SubPx) :=
  let tagged := tagShapedRunsAux winStart runs
  stopsFromTaggedGlyphsAux chars (winEnd.getD chars.size) baseX none tagged

/-- Filter `(scalarIdx, xSub)` stops to retain the deterministic first visual occurrence of each
scalar boundary (matching left-to-right visual scan order; non-adjacent revisited bidi mark slots
resolve to the first visual edge), guaranteeing `List.Nodup (stops.map Prod.fst)` (`W10-3`). -/
def dedupStopsByScalarAux (seen : List Nat) : List (Nat × SubPx) → List (Nat × SubPx)
  | [] => []
  | (s, x) :: rest =>
    if seen.contains s then dedupStopsByScalarAux seen rest
    else (s, x) :: dedupStopsByScalarAux (s :: seen) rest

/-- Build globally deduplicated UAX #29 grapheme-aligned `(scalarIdx, xSub)` stops in left-to-right
visual scan order across multi-run or non-adjacent revisited cluster lists (`W10-3`). -/
def stopsFromShapedRunsBidi (chars : Array Char) (winStart : Nat) (baseX : SubPx)
    (runs : List InlineRun) (winEnd : Option Nat := none) : List (Nat × SubPx) :=
  dedupStopsByScalarAux [] (stopsFromShapedRuns chars winStart baseX runs winEnd)

/-- Accumulate UAX #29 grapheme-aligned `(scalarIdx, xSub)` caret stops across `[loBnd, cap]`:
- Skips off-screen LTR pre-window glyphs (`bndIdx < loBnd`) and LTR trailing post-window glyphs
  (`rawPos ≥ cap` with no later in-window glyph) without charging phantom `xAdvance` (`W11-2`);
- Advances `curX` across RTL visual-left glyphs (`rawPos ≥ cap` preceding an in-window glyph) so RTL
  in-window glyphs sit at their true visual X coordinate (`Opus H1` cure);
- Includes `p.1 == cap` ligature inner boundaries without charging post-`cap` ligature width (`Opus M4` cure). -/
def stopsFromWindowedGlyphsAux (chars : Array Char) (loBnd cap : Nat) (curX : SubPx)
    (prevBnd : Option Nat) (tagged : List (Nat × ShapedGlyph)) : List (Nat × SubPx) :=
  match tagged with
  | [] =>
    let endBnd := snapToGraphemeStart chars cap
    if prevBnd == some endBnd then [] else [(endBnd, curX)]
  | (runBase, g) :: rest =>
    let rawPos := runBase + g.cluster
    let hasLaterInWindow := rest.any (fun (rb, rg) => rb + rg.cluster < cap)
    if rawPos ≥ cap then
      if hasLaterInWindow then
        let endBnd := snapToGraphemeStart chars cap
        let headStop := if prevBnd == some endBnd then [] else [(endBnd, curX)]
        headStop ++ stopsFromWindowedGlyphsAux chars loBnd cap (curX + g.xAdvance) (some endBnd) rest
      else
        stopsFromWindowedGlyphsAux chars loBnd cap curX prevBnd rest
    else
      let bndIdx := snapToGraphemeStart chars rawPos
      let endBnd := snapToGraphemeStart chars cap
      let rawInner :=
        if g.innerStops.isEmpty then []
        else expandLigatureInnerStopsAux chars cap runBase 0 g.xAdvance (g.innerStops.length + 1) 1 g.innerStops
      let winInner := rawInner.filter (fun p => p.1 ≥ loBnd && p.1 ≤ cap)
      if bndIdx < loBnd then
        match winInner with
        | [] =>
          stopsFromWindowedGlyphsAux chars loBnd cap curX prevBnd rest
        | (_, firstOff) :: _ =>
          let shifted := winInner.map (fun (b, off) => (b, curX + (off - firstOff)))
          let endCapOff? := (winInner.find? (fun p => p.1 == endBnd)).map Prod.snd
          let fullEndOff := match endCapOff? with
            | some capOff => if hasLaterInWindow then g.xAdvance else capOff
            | none => g.xAdvance
          let visAdv := fullEndOff - min fullEndOff firstOff
          let lastBnd := match shifted.reverse with
            | (b, _) :: _ => some b
            | [] => prevBnd
          shifted ++ stopsFromWindowedGlyphsAux chars loBnd cap (curX + visAdv) lastBnd rest
      else
        let headStop := if prevBnd == some bndIdx then [] else [(bndIdx, curX)]
        let innerList := winInner.map (fun (b, off) => (b, curX + off))
        let endCapOff? := (winInner.find? (fun p => p.1 == endBnd)).map Prod.snd
        let visAdv := match endCapOff? with
          | some capOff => if hasLaterInWindow then g.xAdvance else capOff
          | none => g.xAdvance
        let lastBnd := match innerList.reverse with
          | (b, _) :: _ => some b
          | [] => some bndIdx
        headStop ++ innerList ++
          stopsFromWindowedGlyphsAux chars loBnd cap (curX + visAdv) lastBnd rest

/-- `O(1)` bounds-checked `Array Bool` read (`false` outside bounds, `W11-2`). -/
@[inline] def bitmapTest (seen : Array Bool) (s : Nat) : Bool :=
  if h : s < seen.size then seen[s] else false

/-- `O(1)` bounds-checked `Array Bool` mark (`W11-2`). -/
@[inline] def bitmapSet (seen : Array Bool) (s : Nat) : Array Bool :=
  if h : s < seen.size then seen.set s true else seen

/-- Single-pass `O(N)` `Array Bool` bitmap stop deduplicator (`W11-2` cure for `W10-3-F3` & `W10-3-F5`):
preserves left-to-right first visual occurrence across LTR, RTL, and revisited bidi mark runs,
guaranteeing `List.Nodup (stops.map Prod.fst)`. -/
def dedupStopsBitmapAux (seen : Array Bool) :
    List (Nat × SubPx) → List (Nat × SubPx)
  | [] => []
  | (s, x) :: rest =>
    if bitmapTest seen s then
      dedupStopsBitmapAux seen rest
    else
      (s, x) :: dedupStopsBitmapAux (bitmapSet seen s) rest

/-- Deduplicate `(scalarIdx, xSub)` stops in `O(N)` time via an `Array Bool` bitmap (`W11-2`). -/
def dedupStopsBitmap (cap : Nat) (rawStops : List (Nat × SubPx)) : List (Nat × SubPx) :=
  let safeCap := min 65536 cap
  let boundedStops := rawStops.filter (fun p => p.1 ≤ safeCap)
  let seen0 := Array.replicate (safeCap + 1) false
  dedupStopsBitmapAux seen0 boundedStops

/-- Build globally deduplicated, `[winStart, winEnd]`-clamped UAX #29 grapheme-aligned `(scalarIdx, xSub)`
stops in `O(N)` time across LTR, RTL, and multi-grapheme ligature runs (`W11-2`). -/
def stopsFromShapedRunsWindowed (chars : Array Char) (winStart : Nat) (baseX : SubPx)
    (runs : List InlineRun) (winEnd : Option Nat := none) : List (Nat × SubPx) :=
  let cap := min chars.size (winEnd.getD chars.size)
  let loBnd := snapToGraphemeStart chars (min cap winStart)
  let tagged := tagShapedRunsAux winStart runs
  let raw := stopsFromWindowedGlyphsAux chars loBnd cap baseX none tagged
  dedupStopsBitmap cap raw

/-- Position the `InlineRenameState` caret using exact HarfBuzz-shaped `InlineRun` advances
with `[winStart, winEnd]` window filtering, terminal x-span preservation, and `O(N)` bitmap
cluster-stop deduplication (`W9-3` / `W10-3` / `W11-2`). -/
def clickAtShapedRuns (ir : InlineRenameState) (relXPx : Int) (runs : List InlineRun)
    (winStart : Nat := 0) (baseX : SubPx := 0) (winEnd : Option Nat := none) : InlineRenameState :=
  let chars := ir.text.toList.toArray
  if chars.isEmpty then { ir with cursor := 0, selectAll := false }
  else
    let showPill := ir.selectAll && !ir.text.isEmpty && ir.preedit.isEmpty
    let stops := stopsFromShapedRunsWindowed chars winStart baseX runs winEnd
    let relSub : Int := (relXPx - Int.ofNat (renameTextOriginPx showPill)) * Int.ofNat subPerPx
    clickAtStops ir relSub stops

/-- Outcome of a key press inside the inline rename box. -/
inductive KeyOutcome where
  | editing (next : InlineRenameState)
  | commit (rowId newTitle : String)
  | cancel
  deriving Repr, BEq

def onKey (ir : InlineRenameState) (sym mods : UInt32) : KeyOutcome :=
  let kmods := maskKeyMods mods
  let shift := (kmods &&& 1) != 0
  let ctrl := (kmods &&& 2) != 0
  let alt := (kmods &&& 4) != 0
  let logo := (kmods &&& 8) != 0
  let primary := (ctrl || logo) && !alt
  let wordMod := (ctrl || alt) && !logo
  let lower := if 0x41 ≤ sym && sym ≤ 0x5a then sym + 0x20 else sym
  if sym == 0xff1b then
    if !ir.preedit.isEmpty then .editing { ir with preedit := "", imeCaret := {} }
    else .cancel
  else if sym == 0xff0d || sym == 0xff8d then
    let trimmed := ir.text.trimAscii.toString
    if trimmed.isEmpty || trimmed == ir.original then .cancel
    else .commit ir.rowId trimmed
  else if primary && !shift && lower == 0x61 then
    .editing { ir with selectAll := !ir.text.isEmpty, cursor := ir.text.length }
  else if primary && !shift && lower == 0x75 then -- Cmd/Ctrl+U clears entire line (or active preedit first)
    if !ir.preedit.isEmpty then .editing { ir with preedit := "", imeCaret := {} }
    else .editing { ir with text := "", cursor := 0, selectAll := false, preedit := "", imeCaret := {} }
  else if sym == 0xff51 then -- Left (or Ctrl/Alt+Left word jump)
    let cs := ir.text.toList.toArray
    let cur := min ir.cursor cs.size
    let nextCur :=
      if ir.selectAll then 0
      else if wordMod then prevWordGraphemePos cs cur
      else prevGraphemePos cs cur
    .editing { ir with cursor := nextCur, selectAll := false }
  else if sym == 0xff53 then -- Right (or Ctrl/Alt+Right word jump)
    let cs := ir.text.toList.toArray
    let cur := min ir.cursor cs.size
    let nextCur :=
      if ir.selectAll then cs.size
      else if wordMod then nextWordGraphemePos cs cur
      else nextGraphemePos cs cur
    .editing { ir with cursor := nextCur, selectAll := false }
  else if sym == 0xff50 then -- Home
    .editing { ir with cursor := 0, selectAll := false }
  else if sym == 0xff57 then -- End
    .editing { ir with cursor := ir.text.length, selectAll := false }
  else if sym == 0xff08 || (ctrl && !alt && !logo && !shift && lower == 0x77) then -- Backspace / Ctrl+W
    if !ir.preedit.isEmpty then .editing { ir with preedit := "", imeCaret := {} }
    else if ir.selectAll || (logo && !ctrl && !alt) then
      .editing { ir with text := "", cursor := 0, selectAll := false }
    else
      let cs := ir.text.toList
      let arr := cs.toArray
      let cur := min ir.cursor arr.size
      if cur == 0 then .editing ir
      else
        let prev := if wordMod || lower == 0x77 then prevWordGraphemePos arr cur else prevGraphemePos arr cur
        let endCur := snapToGraphemeEnd arr cur
        let nextCs := cs.take prev ++ cs.drop endCur
        .editing { ir with text := String.ofList nextCs, cursor := prev, selectAll := false }
  else if sym == 0xffff then -- Delete (or Ctrl/Alt+Delete word delete)
    if !ir.preedit.isEmpty then .editing { ir with preedit := "", imeCaret := {} }
    else if ir.selectAll then .editing { ir with text := "", cursor := 0, selectAll := false }
    else
      let cs := ir.text.toList
      let arr := cs.toArray
      let cur := min ir.cursor arr.size
      if cur ≥ arr.size then .editing ir
      else
        let startCur := snapToGraphemeStart arr cur
        let nxt := if wordMod then nextWordGraphemePos arr cur else nextGraphemePos arr cur
        let nextCs := cs.take startCur ++ cs.drop nxt
        .editing { ir with text := String.ofList nextCs, cursor := startCur, selectAll := false }
  else
    .editing ir

end InlineRenameState

/-- Topbar configuration for `SidebarTree` (`35px` height, aligned with `Toolbar.topbarHeightPx`). -/
structure SidebarTopbarConfig where
  title : String := ""
  showToggle : Bool := true
  showBackForward : Bool := false
  canBack : Bool := false
  canForward : Bool := false
  showSearch : Bool := true
  showNew : Bool := true
  newIcon : String := "new-note"
  deriving DecidableEq, Repr, Inhabited

private def buildTopbarIconBtn (theme : LeanUI.Theme) (hitId : Nat) (icName : String)
    (enabled : Bool := true) (hoveredId : Option Nat := none) : WidgetNode :=
  let pal := theme.palette
  let isHov := enabled && hoveredId == some hitId
  let bg : Color :=
    if isHov then (if theme.isDark then withAlpha pal.textPrimary 0x14 else withAlpha pal.textStrong 0x0E)
    else 0x00000000
  let fg : Color :=
    if !enabled then pal.textFaint
    else if isHov then pal.textStrong
    else pal.textMuted
  let btn :=
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withJustify .center
        |>.withFixedSize (pxToSub 26) (pxToSub 26))
      bg (CornerRadii.uniform (pxToSub 6)) BorderStyle.none
      [icon icName fg 14]
      (if enabled then some hitId else none)
  if enabled then WidgetNode.focusable hitId btn else btn

/-- Build the `35px` aligned sidebar topbar. -/
def buildSidebarTopbar (theme : LeanUI.Theme) (sidebarWidthPx : Nat) (cfg : SidebarTopbarConfig)
    (hoveredHitId : Option Nat := none) : WidgetNode :=
  let pal := theme.palette
  let leftBtns : List WidgetNode :=
    (if cfg.showToggle then [buildTopbarIconBtn theme topbarToggleHitId "sidebar" true hoveredHitId] else []) ++
    (if cfg.showBackForward then
      [buildTopbarIconBtn theme topbarBackHitId "back" cfg.canBack hoveredHitId,
       buildTopbarIconBtn theme topbarForwardHitId "forward" cfg.canForward hoveredHitId]
     else []) ++
    (if !cfg.title.isEmpty then
      let tStyle := { (uiText theme pal.textSecondary 500) with sizeSub := pxToSub 12, lineHeightSub := pxToSub 16 }
      [measuredLabel (pxToSub 16) [unshapedRun tStyle cfg.title]]
     else [])
  let rightBtns : List WidgetNode :=
    (if cfg.showSearch then [buildTopbarIconBtn theme topbarSearchHitId "search" true hoveredHitId] else []) ++
    (if cfg.showNew then [buildTopbarIconBtn theme topbarNewHitId cfg.newIcon true hoveredHitId] else [])
  WidgetNode.box
    (BoxStyle.row (pxToSub 4)
      |>.withAlign .center
      |>.withJustify .spaceBetween
      |>.withPadding (Edges.xy (pxToSub 8) 0)
      |>.withFixedSize (pxToSub sidebarWidthPx) (pxToSub 35))
    [WidgetNode.box (BoxStyle.row (pxToSub 2) |>.withAlign .center) leftBtns,
     WidgetNode.box (BoxStyle.row (pxToSub 2) |>.withAlign .center) rightBtns]

/-- Build the in-place `InlineRenameState` editor `WidgetNode` inside a `30px` sidebar row.
Uses `InlineRenameState.renameVisibleWindow` so long (`>22`-char) filenames scroll horizontally
around the active UAX #29 grapheme caret instead of clipping the caret off the right edge (`W8-3`). -/
def buildInlineRenameField (theme : LeanUI.Theme) (availW : SubPx) (ir : InlineRenameState) : WidgetNode :=
  let pal := theme.palette
  let txtStyle := { (uiText theme pal.textStrong) with lineHeightSub := pxToSub 18 }
  let ellStyle := { txtStyle with color := pal.textMuted }
  let preStyle := { txtStyle with color := pal.accent, underline := true }
  let caret : WidgetNode :=
    WidgetNode.rrect
      (BoxStyle.row 0 |>.withFixedSize (pxToSub 2) (pxToSub 15))
      pal.accent (CornerRadii.uniform (pxToSub 1)) BorderStyle.none []
  let innerW := InlineRenameState.renameFieldInnerWSub availW
  let showSelectAllPill := ir.selectAll && !ir.text.isEmpty && ir.preedit.isEmpty
  let outerPadX : SubPx := pxToSub (InlineRenameState.renameOuterPadPx showSelectAllPill)
  let pillPadX : SubPx := pxToSub (InlineRenameState.renamePillPadPx showSelectAllPill)
  let boxW : SubPx := innerW + 2 * pillPadX
  let content : List WidgetNode :=
    if showSelectAllPill then
      [WidgetNode.rrect
        (BoxStyle.row 0 |>.withAlign .center |>.withPadding (Edges.xy pillPadX 0))
        pal.accentMuted (CornerRadii.uniform (pxToSub 3)) BorderStyle.none
        [WidgetNode.text
          { (BoxStyle.row 0 |>.withFixedSize innerW (pxToSub 18)) with clip := true }
          (pxToSub 18) [unshapedRun txtStyle ir.text]]]
    else
      let cs := ir.text.toList
      let chars := cs.toArray
      let cur := snapToGraphemeStart chars (min ir.cursor chars.size)
      let (winStart, winEnd, hasEll) :=
        InlineRenameState.renameVisibleWindow chars cur innerW ir.preedit.length 7
      let beforeStr := String.ofList ((cs.drop winStart).take (cur - winStart))
      let afterStr := String.ofList ((cs.drop cur).take (winEnd - cur))
      let (preBefore, preAfter) := ir.imeCaret.splitPreedit ir.preedit
      (if hasEll then [measuredLabel (pxToSub 18) [unshapedRun ellStyle "…"]] else []) ++
      (if beforeStr.isEmpty then [] else [measuredLabel (pxToSub 18) [unshapedRun txtStyle beforeStr]]) ++
      (if preBefore.isEmpty then [] else [measuredLabel (pxToSub 18) [unshapedRun preStyle preBefore]]) ++
      (if ir.imeCaret.hidden then [] else [caret]) ++
      (if preAfter.isEmpty then [] else [measuredLabel (pxToSub 18) [unshapedRun preStyle preAfter]]) ++
      (if afterStr.isEmpty then [] else [measuredLabel (pxToSub 18) [unshapedRun txtStyle afterStr]])
  WidgetNode.focusable inlineRenameHitId <|
    WidgetNode.rrect
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withPadding (Edges.xy outerPadX 0)
        |>.withFixedSize availW (pxToSub 24))
      pal.surface
      (CornerRadii.uniform (pxToSub 7))
      (BorderStyle.uniform theme.borderWidth pal.borderStrong)
      [WidgetNode.box
        { (BoxStyle.row 0 |>.withAlign .center |>.withFixedSize boxW (pxToSub 18)) with clip := true }
        content]
      (some inlineRenameHitId)

/-- Build one frosted `SidebarRow` (`30px` height, `9px` radius; `18px` for section headers; `32px` for footer). -/
def buildKitSidebarRow (theme : LeanUI.Theme) (innerW : SubPx) (row : SidebarRow)
    (sel : SelectionState String) (hoveredHitId : Option Nat := none)
    (inlineRename : Option InlineRenameState := none) (spinnerPhase : Nat := 0) : WidgetNode :=
  let pal := theme.palette
  let isSelected := sel.isSelected row.id
  let isCut := sel.isCut row.id
  let rowHovered := hoveredHitId == some row.widgetId
  let plusHitId := rowPlusHitBase + row.widgetId
  let plusHovered := hoveredHitId == some plusHitId
  let discHitId := rowDisclosureHitBase + row.widgetId
  let isHovered := rowHovered || plusHovered || hoveredHitId == some discHitId
  let monoSmall := tabularMonoText theme 11 15 pal.textMuted

  match row.kind with
  | .sectionHeader =>
    let secStyle := { (captionText theme pal.textMuted 500) with
      sizeSub := pxToSub 11, lineHeightSub := pxToSub 15 }
    let trail : List WidgetNode :=
      if !row.hasPlusAction then []
      else
        let pBg : Color :=
          if plusHovered then
            if theme.isDark then withAlpha pal.textPrimary 0x22 else withAlpha pal.textStrong 0x16
          else 0x00000000
        let pFg : Color := if plusHovered || rowHovered then pal.textStrong else pal.textFaint
        [WidgetNode.focusable plusHitId <|
          WidgetNode.rrect
            (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize (pxToSub 20) (pxToSub 18))
            pBg (CornerRadii.uniform (pxToSub 5)) BorderStyle.none
            [icon "plus" pFg 13]
            (some plusHitId)]
    WidgetNode.box
      (BoxStyle.row 0
        |>.withAlign .center
        |>.withPadding (Edges.trbl 0 (pxToSub 6) 0 (pxToSub 10))
        |>.withMargin (Edges.trbl (pxToSub 6) 0 (pxToSub 2) 0)
        |>.withFixedSize innerW (pxToSub 20))
      ([measuredLabel (pxToSub 15) [unshapedRun secStyle row.title] 1] ++ trail)

  | _ =>
    let isFooter := row.kind == .footer
    let isNav := row.kind == .nav
    let isFolder := row.kind == .folder
    let isTreeChild := (isFolder || row.kind == .item) && row.depth > 0
    let padLeft : SubPx :=
      if isFooter || isNav then pxToSub 10
      else pxToSub 10 + row.depth * pxToSub 16
    let padRight : SubPx := pxToSub 8
    let leadSize : SubPx := pxToSub 16
    let treeLineColor : Color := if theme.isDark then pal.borderSubtle else 0xC6C5BEFF
    let selectedBg : Color :=
      if theme.isDark then withAlpha pal.textPrimary 0x18
      else withAlpha pal.textStrong 0x11
    let hoverBg : Color :=
      if theme.isDark then withAlpha pal.textPrimary 0x10
      else withAlpha pal.textStrong 0x0B
    let rowBg : Color :=
      if isSelected && !isFooter then selectedBg
      else if isHovered then hoverBg
      else 0x00000000

    let rawIcColor : Color :=
      match row.iconColor with
      | some c => c
      | none =>
        if isSelected && !isFooter then pal.textStrong
        else if isHovered then pal.textPrimary
        else pal.textMuted
    let icColor : Color := if isCut then withAlpha rawIcColor 0x70 else rawIcColor

    let resolvedIconName : String :=
      if isFolder then (if row.expanded then "folder-open" else "folder")
      else row.icon

    let innerIcon : WidgetNode :=
      if row.isRunning then spinner pal.accent spinnerPhase 15
      else icon resolvedIconName icColor 15

    let dotColor : Color :=
      match row.statusDot with
      | some c => if row.isRunning then 0 else c
      | none => 0

    let leadNode : WidgetNode :=
      .mk none false false
        (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize leadSize leadSize)
        (.treeDecoration isTreeChild row.isLastSibling row.hasVisibleChildren row.ancestorRails
          treeLineColor dotColor (if isSelected then selectedBg else pal.sidebar))
        [innerIcon]

    let rawLblColor : Color :=
      if isFooter then (if isHovered then pal.textPrimary else pal.textSecondary)
      else if isSelected then pal.textStrong
      else if isFolder then pal.textSecondary
      else if isNav then (if isHovered then pal.textPrimary else pal.textSecondary)
      else pal.textPrimary
    let lblColor : Color := if isCut then withAlpha rawLblColor 0x70 else rawLblColor
    let lblWeight : Nat := if isSelected then 500 else 400
    let lblStyle : TextStyle := { (uiText theme lblColor lblWeight) with lineHeightSub := pxToSub 17 }

    -- Check whether this row is currently being renamed inline
    let activeRename? := inlineRename.filter (·.rowId == row.id)

    -- Trailing count pill / disclosure chevron / hover `+` / shortcut
    let countStr : String :=
      if !row.badgeText.isEmpty then row.badgeText
      else match row.badge with
        | some n => if n > 0 then toString n else ""
        | none => ""

    let badgeNodes : List WidgetNode :=
      if activeRename?.isSome then []
      else if row.expandable then
        let chevName := if row.expanded then "chevron-down" else "chevron-right"
        [WidgetNode.focusable discHitId <|
          WidgetNode.box
            { BoxStyle.row (pxToSub 6) with
              align := .center, justify := .center,
              padding := Edges.xy (pxToSub 4) 0,
              minHeight := pxToSub 22, maxHeight := pxToSub 22 }
            ((if countStr.isEmpty then [] else [measuredLabel (pxToSub 15) [unshapedRun monoSmall countStr]]) ++
             [icon chevName pal.textFaint 11])
            (some discHitId)]
      else if !countStr.isEmpty then
        let pillFill : Color :=
          if theme.isDark then withAlpha pal.textPrimary 0x14 else withAlpha pal.textStrong 0x0E
        [WidgetNode.rrect
          { BoxStyle.row 0 with
            align := .center, justify := .center,
            padding := Edges.xy (pxToSub 6) 0,
            minWidth := pxToSub 20, minHeight := pxToSub 17, maxHeight := pxToSub 17 }
          pillFill (CornerRadii.uniform (pxToSub 8)) BorderStyle.none
          [measuredLabel (pxToSub 15) [unshapedRun monoSmall countStr]]]
      else []

    let trailNodes : List WidgetNode :=
      if activeRename?.isSome then []
      else if row.hasPlusAction && isHovered then
        let pBg : Color :=
          if plusHovered then
            if theme.isDark then withAlpha pal.textPrimary 0x22 else withAlpha pal.textStrong 0x16
          else 0x00000000
        let pFg : Color := if plusHovered then pal.textStrong else pal.textMuted
        [WidgetNode.focusable plusHitId <|
          WidgetNode.rrect
            (BoxStyle.row 0 |>.withAlign .center |>.withJustify .center |>.withFixedSize (pxToSub 20) (pxToSub 20))
            pBg (CornerRadii.uniform (pxToSub 5)) BorderStyle.none
            [icon "plus" pFg 13]
            (some plusHitId)]
      else if !row.shortcut.isEmpty && (!isNav || isHovered) then
        [measuredLabel (pxToSub 15) [unshapedRun { monoSmall with color := pal.textFaint } row.shortcut]]
      else []

    let badgeReservePx : Nat :=
      if badgeNodes.isEmpty then 0
      else if row.expandable then
        (if countStr.isEmpty then 0 else countStr.length * 7 + 6) + 22 + 8
      else
        max 22 (countStr.length * 7 + 14) + 8
    let trailReservePx : Nat :=
      if trailNodes.isEmpty then 0
      else if row.hasPlusAction && isHovered then 28
      else row.shortcut.length * 7 + 12
    let trailReserveSub : SubPx := pxToSub (badgeReservePx + trailReservePx)

    let availTitleW : SubPx :=
      let used := padLeft + padRight + leadSize + pxToSub 8 + trailReserveSub
      if innerW > used + pxToSub 24 then innerW - used else pxToSub 24

    let titleOrRenameNode : WidgetNode :=
      match activeRename? with
      | some ir =>
        let editorW :=
          let used := padLeft + padRight + leadSize + pxToSub 8
          if innerW > used + pxToSub 32 then innerW - used else pxToSub 48
        buildInlineRenameField theme editorW ir
      | none =>
        WidgetNode.text
          { BoxStyle.row 0 with
            grow := 1,
            minWidth := pxToSub 20, maxWidth := availTitleW,
            minHeight := pxToSub 17, maxHeight := pxToSub 17,
            clip := true }
          (pxToSub 17) [unshapedRun lblStyle row.title]

    let pillH : SubPx := if isFooter then pxToSub 32 else pxToSub 30
    let pillR : SubPx := if isNav || isFooter then pxToSub 10 else pxToSub 9
    WidgetNode.focusable row.widgetId <|
      WidgetNode.rrect
        (BoxStyle.row (pxToSub 8)
          |>.withAlign .center
          |>.withPadding (Edges.trbl 0 padRight 0 padLeft)
          |>.withFixedSize innerW pillH)
        rowBg
        (CornerRadii.uniform pillR)
        BorderStyle.none
        ([leadNode, titleOrRenameNode] ++ badgeNodes ++ trailNodes)
        (some row.widgetId)

/-- Vertical logical-pixel slot occupied by a non-footer `SidebarRow` inside `rosterInner`
(`20px` + `6px` top + `2px` bottom margin = `28px` for `.sectionHeader`; `30px` for body rows). -/
@[inline] def sidebarBodyRowSlotPx (row : SidebarRow) : Nat :=
  if row.kind == .sectionHeader then 28 else 30

/-- Viewport-gated spinner predicate (`Orb` `#2892`): returns `true` iff at least one footer row has
`isRunning == true` OR at least one running body row intersects the visible roster viewport
`[scrollPx, scrollPx + rosterH]`, avoiding `12 fps` spinner wakeups when all running rows are scrolled
offscreen or zero rows are running. -/
def hasVisibleRunningSidebarRow (rows : Array SidebarRow) (viewportHeightPx : Nat)
    (scrollSub : SubPx) : Bool :=
  let (footerRows, bodyRows) := rows.toList.partition (·.kind == .footer)
  if footerRows.any (·.isRunning) then true
  else
    let footerH : Nat := if footerRows.isEmpty then 0 else footerRows.length * 34 + 10
    let rosterH : Nat := viewportHeightPx - min viewportHeightPx (35 + footerH)
    if rosterH == 0 then false
    else
      let scrollPx : Nat := scrollSub / subPerPx
      let viewEnd : Nat := scrollPx + rosterH
      let rec go (rem : List SidebarRow) (curY : Nat) : Bool :=
        match rem with
        | [] => false
        | r :: rs =>
          let slotH := sidebarBodyRowSlotPx r
          let endY := curY + slotH
          if r.isRunning && endY > scrollPx && curY < viewEnd then true
          else go rs (endY + 1)
      go bodyRows 4

/-- Build the complete frosted `SidebarTree` pane (`sidebarWidthPx × viewportHeightPx`). -/
def buildKitSidebar (theme : LeanUI.Theme) (sidebarWidthPx viewportHeightPx : Nat)
    (topbar : SidebarTopbarConfig) (rows : Array SidebarRow) (sel : SelectionState String)
    (scrollYPx : Nat := 0) (hoveredHitId : Option Nat := none)
    (inlineRename : Option InlineRenameState := none) (spinnerPhase : Nat := 0)
    (scrollYSub : Option SubPx := none) : WidgetNode :=
  let pal := theme.palette
  let sbWSub := pxToSub sidebarWidthPx
  let innerW := if sbWSub > pxToSub 12 then sbWSub - pxToSub 12 else sbWSub
  let annotated := annotateTreeRails rows
  let (footerRows, bodyRows) := annotated.toList.partition (·.kind == .footer)

  let topbarNode := buildSidebarTopbar theme sidebarWidthPx topbar hoveredHitId
  let footerH : Nat := if footerRows.isEmpty then 0 else footerRows.length * 34 + 10
  let rosterH : Nat := viewportHeightPx - min viewportHeightPx (35 + footerH)

  let bodyWidgets := bodyRows.map fun r =>
    buildKitSidebarRow theme innerW r sel hoveredHitId inlineRename spinnerPhase

  let rosterInner : WidgetNode :=
    WidgetNode.box
      { (BoxStyle.col (pxToSub 1)
          |>.withPadding (Edges.xy (pxToSub 6) (pxToSub 4))) with
        minWidth := sbWSub, maxWidth := sbWSub }
      bodyWidgets

  let effOffsetSub : SubPx := scrollYSub.getD (pxToSub scrollYPx)
  let rosterScroll : WidgetNode :=
    WidgetNode.scrollClip
      (BoxStyle.col 0
        |>.withFixedSize sbWSub (pxToSub (max 1 rosterH)))
      { offsetY := effOffsetSub, showScrollbar := false }
      rosterInner
      (some sidebarScrollId)
      (hitTestable := false)

  let footerNodes : List WidgetNode :=
    if footerRows.isEmpty then []
    else
      let fWidgets := footerRows.map fun r =>
        buildKitSidebarRow theme innerW r sel hoveredHitId inlineRename spinnerPhase
      [WidgetNode.rrect
        (BoxStyle.col (pxToSub 2)
          |>.withPadding (Edges.xy (pxToSub 6) (pxToSub 4))
          |>.withFixedSize sbWSub (pxToSub footerH))
        0x00000000 CornerRadii.zero
        { widths := Edges.trbl theme.borderWidth 0 0 0, color := pal.borderSubtle }
        fWidgets]

  WidgetNode.box
    (BoxStyle.col 0
      |>.withFixedSize sbWSub (pxToSub viewportHeightPx)
      |>.withBg pal.sidebar)
    ([topbarNode, rosterScroll] ++ footerNodes)

end LeanUI.Kit.SidebarTree
