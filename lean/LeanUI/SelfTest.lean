import LeanUI.EditorInputTests
import LeanUI.RetainedTests
import LeanUI.Defs
import LeanUI.FFI
import LeanUI.Json
import LeanUI.WebView
import LeanUI.Text
import LeanUI.V2Defs
import LeanUI.Vulkan
import LeanUI.Runtime
import LeanUI.Widgets.Composer
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.CommandPalette
import LeanUI.Kit.ContextMenu
import LeanUI.Kit.Shaper
import LeanUI.Kit.Media
import LeanUI.Kit.ShellController
/-!
# LeanUI.SelfTest — headless `Prim.image` and DMA-BUF import self-test (`lean-ui-selftest`)

CPU texels land exactly at 1:1, rounded corners and clips cut them, slot 0 only, a missing image
keeps the placeholder, and the Vulkan offscreen readback matches the CPU frame (within 2 levels
where SDF edges are involved). Then, when the device imports DMA-BUFs (lavapipe does, for a LINEAR
memfd), the GPU draws imported buffers with no CPU pixels exactly as the CPU draws the same bytes.

Without a Vulkan device the GPU half is skipped, unless `LEANUI_REQUIRE_GPU=1`.
Exit code 0 = pass.
-/
namespace LeanUI.SelfTest

open LeanUI

def frameStatsSelfTest : IO Unit := do
  let base := "12  0 3 0 24"
  unless FrameStats.parseRow base == some ([12, 0, 3, 0, 24], none) &&
      FrameStats.parseRow (base ++ " 1 2 0 1 0 NA NA NA 12000000") ==
        some ([12, 0, 3, 0, 24], some [some 1, some 2, some 0, some 1, some 0,
          none, none, none, some 12000000]) &&
      (FrameStats.parseRow (base ++ " 1")).isNone do
    throw (IO.userError "frame stats must distinguish unavailable stages, zeros and truncated rows")

/-- One pump, same coordinates and direction, late source announcements, and a final
source-only update. Only the two consecutive finger frames should merge. -/
def mixedScrollSelfTest : IO Unit := do
  let ptr (opcode : UInt32) (args : Array Wayland.WlWireArg) : Wayland.WlWireEvent :=
    { tag := Wayland.tagPointer, proxy := 0, opcode, args }
  let frame (ms src : UInt32) (delta : Int) :=
    #[ptr 4 #[.uint ms, .uint 0, .fixed delta], ptr 6 #[.uint src], ptr 5 #[]]
  let wire := frame 10 0 4 ++ frame 11 1 8 ++ frame 12 1 12 ++ frame 13 0 16 ++ #[ptr 6 #[.uint 2]]
  let (wl, runs) ← Wayland.translateEventRuns {} wire 14
  let rt : Runtime.RuntimeState (Array (UInt32 × Int)) := { app := #[], wayland := wl }
  let result := Runtime.applyEventRuns rt (Runtime.coalesceEventRuns runs) fun st seen ev =>
    match ev with
    | .scroll _ _ _ dy => (seen.push (st.wayland.axisSource, dy), none)
    | _ => (seen, none)
  unless result.app == #[(0, 1), (1, 5), (0, 4)] && result.wayland.axisSource == 2 do
    throw <| IO.userError s!"mixed scroll: {result.app}, final source {result.wayland.axisSource}"

/-- Wayland `zwp_pointer_gesture_pinch_v1` and `zwp_pointer_gesture_swipe_v1` wire records translate
to `.pinchBegin`/`.pinchUpdate`/`.pinchEnd` and `.swipeBegin`/`.swipeUpdate`/`.swipeEnd`, brake kinetic
scroll on `begin`, and coalesce consecutive updates within a frame while preserving cumulative scale. -/
def pointerGesturesSelfTest : IO Unit := do
  let pinch (opcode : UInt32) (args : Array Wayland.WlWireArg) : Wayland.WlWireEvent :=
    { tag := Wayland.tagPointerPinch, proxy := 0, opcode, args }
  let swipe (opcode : UInt32) (args : Array Wayland.WlWireArg) : Wayland.WlWireEvent :=
    { tag := Wayland.tagPointerSwipe, proxy := 0, opcode, args }
  let ptrMotion (ms : UInt32) (fx fy : Int) : Wayland.WlWireEvent :=
    { tag := Wayland.tagPointer, proxy := 0, opcode := 2, args := #[.uint ms, .fixed fx, .fixed fy] }
  let wire := #[
    ptrMotion 10 (100 * 256) (200 * 256),
    pinch 0 #[.uint 1, .uint 11, .obj 0, .uint 2],
    pinch 1 #[.uint 12, .fixed 8, .fixed (-12), .fixed 288, .fixed 16],
    pinch 1 #[.uint 13, .fixed 4, .fixed (-4), .fixed 320, .fixed 8],
    pinch 2 #[.uint 2, .uint 14, .int 0],
    swipe 0 #[.uint 3, .uint 20, .obj 0, .uint 3],
    swipe 1 #[.uint 21, .fixed (-40), .fixed 8],
    swipe 1 #[.uint 22, .fixed (-20), .fixed 4],
    swipe 2 #[.uint 4, .uint 23, .int 1]
  ]
  let (wl, runs) ← Wayland.translateEventRuns {} wire 25
  let rt : Runtime.RuntimeState (Array String) := { app := #[], wayland := wl }
  let result := Runtime.applyEventRuns rt (Runtime.coalesceEventRuns runs) fun _ seen ev =>
    let tag? : Option String := match ev with
      | .scrollStop f => some s!"stop:{f}"
      | .pinchBegin x y n => some s!"pb:{x},{y},{n}"
      | .pinchUpdate x y dx dy sc rot => some s!"pu:{x},{y},{dx},{dy},{sc},{rot}"
      | .pinchEnd c => some s!"pe:{c}"
      | .swipeBegin x y n => some s!"sb:{x},{y},{n}"
      | .swipeUpdate x y dx dy => some s!"su:{x},{y},{dx},{dy}"
      | .swipeEnd c => some s!"se:{c}"
      | _ => none
    match tag? with
    | some s => (seen.push s, none)
    | none => (seen, none)
  let expected := #[
    "stop:false",
    "pb:6400,12800,2",
    "pu:6400,12800,3,-4,320,24",
    "pe:false",
    "stop:false",
    "sb:6400,12800,3",
    "su:6400,12800,-15,3",
    "se:true"
  ]
  unless result.app == expected do
    throw <| IO.userError s!"pointer gestures: got {result.app}, expected {expected}"
  -- Verify `stepFrameWithRegions` refreshes `vulkan.images` after `onEvent` mutates `st.app`.
  let mkImg (gen : Nat) (r : UInt8) : RasterImage :=
    { width := 2, height := 2, rgba := ByteArray.mk #[r, 0, 0, 255, r, 0, 0, 255, r, 0, 0, 255, r, 0, 0, 255], generation := gen }
  let imgA := mkImg 1 40
  let imgB := mkImg 2 220
  let rtImg0 : Runtime.RuntimeState Nat := {
    app := 1
    wayland := { headless := true, pendingW := 4, pendingH := 4, scale120 := 120 }
    vulkan := { width := 4, height := 4, images := #[imgA] }
    damage := some ⟨0, 0, 4, 4⟩
  }
  let rtImg1 := Runtime.applyEventBatch rtImg0 #[.key 0x20 0 .pressed] fun _ gen ev =>
    match ev with
    | .key 0x20 0 .pressed => (2, some ⟨0, 0, 4, 4⟩)
    | _ => (gen, none)
  let rtImg2 ← Runtime.stepFrameWithRegions rtImg1 (fun _ s _ => (s, none))
    (fun st => pure ((st.atlas, 0x000000FF, #[.image 0 ⟨0, 0, 0, 0⟩ ⟨0, 0, 4, 4⟩ 0 st.app], [], []), []))
    (images := some fun gen => if gen == 2 then #[imgB] else #[imgA])
  unless rtImg2.vulkan.framebuffer.size == 64 && rtImg2.vulkan.framebuffer.get! 0 == 220 do
    throw <| IO.userError s!"stepFrameWithRegions images sync failed: byte0={rtImg2.vulkan.framebuffer.get! 0}"
  IO.println "lean-ui self-test: Wayland pinch/swipe gestures and stepFrameWithRegions image sync"

def hoverDamageSelfTest : IO Unit := do
  let rt : Runtime.RuntimeState Unit := {
    app := ()
    wayland := { scale120 := 120 }
    hitRegions := [(1, ⟨0, 0, 128, 128⟩), (2, ⟨256, 0, 128, 128⟩)] }
  let noAppDamage := fun (_ : Unit) (_ : Event) => ((), none)
  let entered := rt.stepEvent noAppDamage (.pointerMove 0 0)
  let cleanFirst := { entered with damage := none }
  let repeated := cleanFirst.stepEvent noAppDamage (.pointerMove 64 0)
  let switched := repeated.stepEvent noAppDamage (.pointerMove 256 0)
  let left := { switched with damage := none }.stepEvent noAppDamage .pointerLeave
  unless entered.hoveredEntity == some 1 && entered.damage.covers 0 0 &&
      repeated.hoveredEntity == some 1 && !needsRedraw repeated.damage &&
      switched.hoveredEntity == some 2 && switched.damage.covers 0 0 && switched.damage.covers 4 0 &&
      left.hoveredEntity.isNone && left.damage.covers 4 0 && !left.damage.covers 0 0 do
    throw (IO.userError "hover damage: expected scoped enter, idle, switch, and leave")
  IO.println "lean-ui self-test: scoped hover damage and same-entity quiescence"

def runtimeLifecycleSelfTest : IO Unit := do
  -- 1. Focus loss mid-press must clear `pressedEntity` so returning and releasing never ghost-activates.
  let rt0 : Runtime.RuntimeState (Array EntityId) := {
    app := #[]
    wayland := { scale120 := 192 }
    hitRegions := [(42, ⟨10 * 64, 10 * 64, 80 * 64, 30 * 64⟩)]
    focusableOrder := [42] }
  let onEv := fun (seen : Array EntityId) (ev : Event) =>
    match ev with
    | .activate id => (seen.push id, none)
    | _ => (seen, none)
  let pressed := rt0.stepEvent onEv (.pointerButton (20 * 64) (20 * 64) 0x110 true)
  let blurred := pressed.stepEvent onEv (.windowFocus false)
  let refocused := blurred.stepEvent onEv (.windowFocus true)
  let released := refocused.stepEvent onEv (.pointerButton (20 * 64) (20 * 64) 0x110 false)
  unless pressed.pressedEntity == some 42 && blurred.pressedEntity.isNone && released.app.isEmpty do
    throw (IO.userError s!"focus loss mid-press fired ghost activation: {released.app}")
  -- 2. Scale hot-switch (`1.6x -> 2.0x`) clears active scrollbar drag geometry.
  let some dragGeom := scrollbarGeometry ⟨0, 0, 612 * 64, 400 * 64⟩ (1000 * 64) 0
    | throw (IO.userError "expected scrollbar geometry")
  let dragging := { rt0 with
    activeScrollbarDrag := some { regionId := 9, grabOffsetSub := 10, lastPy := 10, geom := dragGeom } }
  let rescaled := dragging.stepEvent onEv (.scale 240)
  unless rescaled.activeScrollbarDrag.isNone && rescaled.wayland.scale120 == 240 do
    throw (IO.userError "scale hot-switch failed to clear activeScrollbarDrag")
  -- 3. Native focused text inputs resolve a non-empty surface-local logical IME cursor rectangle.
  let caret := resolveImeCaretRect Runtime.externalTextOwner (some 5001) none
    [(5001, ⟨240 * 64, 720 * 64, 600 * 64, 42 * 64⟩)]
  unless caret == some ⟨240, 720, 600, 42⟩ do
    throw (IO.userError s!"native IME cursor rect mismatch: {reprStr caret}")
  IO.println "lean-ui self-test: focus-loss press reset, scale drag reset, and native IME cursor rect"

def wordMotionAndSelectionSelfTest : IO Unit := do
  -- 1. Word motion & word deletion (`Ctrl+Left`, `Ctrl+Shift+Left`, `Ctrl+Backspace`, `Ctrl+W`, `Ctrl+Delete`)
  let b0 : Widgets.ComposerBuffer := { text := "alpha beta_2 -> gamma\ndelta", cursorOffset := 27 }
  let some b1 := b0.editKey? 0xff51 2 -- Ctrl+Left -> start of "delta" (22)
    | throw (IO.userError "Ctrl+Left failed")
  unless b1.cursorOffset == 22 do throw (IO.userError s!"Ctrl+Left expected 22, got {b1.cursorOffset}")
  let some b2 := b1.editKey? 0xff51 2 -- Ctrl+Left across '\n' -> 21
    | throw (IO.userError "Ctrl+Left across newline failed")
  unless b2.cursorOffset == 21 do throw (IO.userError s!"Ctrl+Left newline expected 21, got {b2.cursorOffset}")
  let some b3 := b2.editKey? 0xff51 3 -- Ctrl+Shift+Left selects "gamma" (16..21)
    | throw (IO.userError "Ctrl+Shift+Left failed")
  unless b3.selectedText == "gamma" do
    throw (IO.userError s!"Ctrl+Shift+Left selectedText mismatch: {reprStr b3.selectedText}")
  -- 2. `surroundingUtf8` reports distinct `(cursorByte, anchorByte)` on active selection
  let (_, curB, ancB) := b3.surroundingUtf8
  unless curB == 16 && ancB == 21 do
    throw (IO.userError s!"surroundingUtf8 selection bytes mismatch: {(curB, ancB)}")
  -- 3. `insertNewline` replaces active selection cleanly and clears `selectionAnchor`
  let b4 := b3.insertNewline
  unless b4.text == "alpha beta_2 -> \n\ndelta" && !b4.hasSelection do
    throw (IO.userError s!"insertNewline failed to replace selection: {reprStr b4.text}")
  -- 4. CapsLock (`0x10`) never disables Backspace or arrow navigation
  let some b5 := ({ text := "hello", cursorOffset := 5 } : Widgets.ComposerBuffer).editKey? 0xff08 0x10
    | throw (IO.userError "CapsLock blocked Backspace")
  unless b5.text == "hell" do throw (IO.userError s!"CapsLock Backspace got {reprStr b5.text}")
  -- 5. `InlineRenameState` & `CommandPalette` `Ctrl+Backspace` delete one word (not entire text)
  let ir0 := Kit.SidebarTree.InlineRenameState.start "id" "my-project-note.md"
  let ir1 := { ir0 with selectAll := false, cursor := 18 }
  match ir1.onKey 0xff08 2 with
  | .editing ir2 =>
    unless ir2.text == "my-project-note." && ir2.cursor == 16 do
      throw (IO.userError s!"InlineRename Ctrl+Backspace wiped filename: {reprStr ir2.text}")
  | _ => throw (IO.userError "InlineRename Ctrl+Backspace unexpected outcome")
  let cp0 : Kit.CommandPalette.PaletteState := { isOpen := true, query := "open recent file" }
  let (cp1, _, _) := cp0.onKey #[] 0xff08 2
  unless cp1.query == "open recent " do
    throw (IO.userError s!"CommandPalette Ctrl+Backspace wiped query: {reprStr cp1.query}")
  -- 6. Quorum Q5-5 & Q5-6: IME commit replaces active selection; NBSP `U+00A0` acts as word boundary
  let imeSel := ({ text := "a界z", cursorOffset := 2, selectionAnchor := some 1 } : Widgets.ComposerBuffer)
  let imeRes := imeSel.applyImeBatchReplacingSelection 0 0 "é" ""
  unless imeRes.text == "aéz" && !imeRes.hasSelection && imeRes.surroundingUtf8 == ("aéz", 3, 3) do
    throw (IO.userError s!"applyImeBatchReplacingSelection failed: {reprStr imeRes.text}")
  let some nbspRes := ({ text := "foo\u00A0bar", cursorOffset := 7 } : Widgets.ComposerBuffer).editKey? 0xff08 2
    | throw (IO.userError "Ctrl+Backspace on NBSP failed")
  unless nbspRes.text == "foo\u00A0" do
    throw (IO.userError s!"NBSP merged words on Ctrl+Backspace: {reprStr nbspRes.text}")
  IO.println "lean-ui self-test: word motion, CapsLock hygiene, selection-aware insertNewline & surroundingUtf8"

def wave6ReliabilityAndShadowSelfTest : IO Unit := do
  let onAct := fun (seen : Array EntityId) (ev : Event) =>
    match ev with
    | .activate id => (seen.push id, none)
    | _ => (seen, none)
  -- D1: Modal trap opening evicts disallowed background owner; Enter & background click never escape trap.
  let rtBg : Runtime.RuntimeState (Array EntityId) := {
    app := #[]
    wayland := { scale120 := 192 }
    focus := { owner := some 101, traps := [] }
    focusableOrder := [101, 202]
    hitRegions := [(101, ⟨0, 0, 6400, 2000⟩), (202, ⟨0, 3000, 6400, 2000⟩)] }
  let rtTrapped := rtBg.applyFocusTraps [[202]]
  let rtAfterEnter := rtTrapped.stepEvent onAct (.key 0xff0d 0 .pressed)
  let rtBgClick := (rtTrapped.stepEvent onAct (.pointerButton 640 640 0x110 true)).stepEvent onAct
    (.pointerButton 640 640 0x110 false)
  unless rtTrapped.focus.owner.isNone && rtAfterEnter.app.isEmpty && rtBgClick.app.isEmpty do
    throw (IO.userError s!"Wave 6 D1 modal trap leaked activation: enter={rtAfterEnter.app} click={rtBgClick.app}")
  -- D2 & D2b: Empty focusableOrder blocks removed widget activation; Ctrl+Tab & Ctrl+Space do not hijack.
  let rtRemoved : Runtime.RuntimeState (Array EntityId) := {
    app := #[], focus := { owner := some 101 }, focusableOrder := [], hitRegions := [] }
  let rtRemovedEnter := rtRemoved.stepEvent onAct (.key 0xff0d 0 .pressed)
  let rtCtrlTab := rtBg.stepEvent onAct (.key 0xff09 2 .pressed)
  let rtCtrlSpace := rtBg.stepEvent onAct (.key 0x20 2 .pressed)
  unless rtRemovedEnter.app.isEmpty && rtCtrlTab.focus.owner == some 101 && rtCtrlSpace.app.isEmpty do
    throw (IO.userError "Wave 6 D2/D2b empty focusableOrder or Ctrl+Tab/Ctrl+Space guard failed")
  -- D3: Extended grapheme clusters (`e + U+0301` and `👨‍👩‍👧‍👦`) stay atomic under motion, deletion & stops.
  let comb := "e\u0301"
  let fam := "👨‍👩‍👧‍👦"
  for sample in [comb, fam] do
    let n := sample.length
    let bEnd : Widgets.ComposerBuffer := { text := sample, cursorOffset := n }
    let bStart : Widgets.ComposerBuffer := { text := sample, cursorOffset := 0 }
    let some bLeft := bEnd.editKey? 0xff51 0 | throw (IO.userError "grapheme Left failed")
    let some bRight := bStart.editKey? 0xff53 0 | throw (IO.userError "grapheme Right failed")
    let some bBs := bEnd.editKey? 0xff08 0 | throw (IO.userError "grapheme Backspace failed")
    let some bDel := bStart.editKey? 0xffff 0 | throw (IO.userError "grapheme Delete failed")
    let (lines, _, _) := wrapInlineRuns 0 (pxToSub 18)
      (Widgets.buildComposerEditorRuns [Widgets.composerSynthRun {} sample])
    let stops := (editorRows lines n).headD default |>.stops.map Prod.fst
    unless bLeft.cursorOffset == 0 && bRight.cursorOffset == n &&
        bBs.text.isEmpty && bDel.text.isEmpty && stops == [0, n] do
      throw (IO.userError s!"Wave 6 D3 grapheme split on {reprStr sample}: stops={stops}")
  -- D5: 200-char unbroken URL emergency-wraps within maxWidthSub and keeps end caret reachable.
  let url := "https://example.test/" ++ String.ofList (List.replicate 179 'a')
  let (urlLines, urlMaxW, _) := wrapInlineRuns 7680 (pxToSub 18)
    (Widgets.buildComposerEditorRuns [Widgets.composerSynthRun {} url])
  let urlRows := editorRows urlLines url.length
  let endRow := urlRows[editorRowIndex urlRows url.length]!
  let endCaretX := resolveRowCaretX endRow url.length
  unless urlLines.length > 1 && urlMaxW ≤ 7680 && endCaretX ≤ 7680 do
    throw (IO.userError s!"Wave 6 D5 unbroken URL overflowed: lines={urlLines.length} maxW={urlMaxW} endX={endCaretX}")
  -- D6: Non-monotone RTL stop table round-trips click -> caret X (`(scalar 0, xSub 2312)` -> `58 dev px` @ 1.6x).
  let rtlRow : EditorRow := {
    start := 0
    stops := [(5, 0), (4, 462), (3, 924), (2, 1386), (1, 1848), (0, 2312), (6, 2774), (11, 5000)]
    top := 0, height := pxToSub 18 }
  let clickedScalar := hitTestEditorRowX rtlRow 2312
  let paintedXSub := resolveRowCaretX rtlRow clickedScalar
  unless clickedScalar == 0 && paintedXSub == 2312 && roundDev 192 paintedXSub == 58 do
    throw (IO.userError s!"Wave 6 D6 RTL caret round-trip failed: scalar={clickedScalar} xSub={paintedXSub}")
  -- D7 & D9: Shrinking content mid-drag rebases monotonically; zero-travel short scrollbar never captures drag.
  let bounds100 : Rect := ⟨0, 0, 6400, 6400⟩
  let some g12800 := scrollbarGeometry bounds100 12800 6400 | throw (IO.userError "missing g12800")
  let (_, grab0) := g12800.pointerPress 6400 6200 2859
  let drag0 : Runtime.ScrollbarDragState := { regionId := 1, grabOffsetSub := grab0, lastPy := 2859, geom := g12800 }
  let shrunkReg : Runtime.ScrollRegion := { id := 1, bounds := bounds100, limitY := 6400, offsetY := 6400 }
  let some dragRebased := Runtime.reconcileScrollbarDrag (some drag0) [shrunkReg]
    | throw (IO.userError "expected rebased drag")
  let nextOffDown := dragRebased.geom.offsetForThumbTop (2923 - dragRebased.grabOffsetSub)
  unless nextOffDown == 6400 do
    throw (IO.userError s!"Wave 6 D7 shrunk scrollbar drag jumped upward to {nextOffDown}")
  let shortReg : Runtime.ScrollRegion := { id := 2, bounds := ⟨0, 0, 6400, 18 * 64⟩, limitY := 12800, offsetY := 6400 }
  unless (Runtime.hitTestScrollbar [shortReg] 6200 512).isNone do
    throw (IO.userError "Wave 6 D9 zero-travel short scrollbar captured pointer hit")
  -- D8: Geometry publication reconciles `hoveredEntity` at stationary `lastPointerSub`.
  let rtHov0 : Runtime.RuntimeState Unit := {
    app := (), wayland := { headless := true, pendingW := 200, pendingH := 100, scale120 := 120 }
    vulkan := ← Vulkan.initVulkan 200 100
    hitRegions := [(103, ⟨100 * 64, 10 * 64, 50 * 64, 30 * 64⟩)]
    damage := some ⟨0, 0, 200, 100⟩ }
  let rtHov1 := rtHov0.stepEvent (fun _ _ => ((), none)) (.pointerMove (110 * 64) (20 * 64))
  let rtHov2 ← Runtime.stepFrame rtHov1 (fun _ _ => ((), none)) fun st =>
    pure (st.atlas, 0x282828FF, #[], [(103, ⟨160 * 64, 10 * 64, 30 * 64, 30 * 64⟩)], [103])
  Vulkan.shutdownVulkan rtHov2.vulkan
  unless rtHov1.hoveredEntity == some 103 && rtHov2.hoveredEntity.isNone do
    throw (IO.userError s!"Wave 6 D8 post-publication hover stale: {reprStr rtHov2.hoveredEntity}")
  -- Shadow optimization: C11 `blurShadowMask` matches 4-channel `blurBackdrop` byte-for-byte across radii.
  for (mw, mh, sig) in [(32, 24, 1), (48, 36, 3), (64, 40, 8), (53, 29, 12)] do
    let (mask, _) := Vulkan.rasterizeScene mw mh 0x00000000 {}
      #[.quad ⟨6, 5, (mw - 12 : Int), (mh - 10 : Int)⟩ 0xFFFFFFFF 6 0 0]
    let refBlur := Vulkan.blurBackdrop mask mw mh sig
    let fastBlur := Vulkan.blurShadowMask mask mw mh sig
    let pureBlur := Vulkan.blurShadowMaskPure mask mw mh sig
    unless fastBlur == refBlur && pureBlur == refBlur do
      throw (IO.userError s!"Wave 6 shadow alpha blur mismatch at {(mw, mh, sig)}")
  -- Quorum Q6-1..Q6-14 + Muse H1/H2/M1 checks:
  -- (a) Modal trap blocks background scrollbar press; external offset jump rebases mid-drag;
  -- (b) Hover-mutating view terminates repaint after 1 post-publication hover reconciliation!
  let bgSb : Runtime.ScrollRegion := { id := 1, bounds := bounds100, limitY := 12800, offsetY := 6400 }
  let rtModalSb : Runtime.RuntimeState (Array EntityId) := {
    app := #[], focus := { owner := some 202, traps := [[202]] }, scrollRegions := [bgSb] }
  let rtModalSbPressed := rtModalSb.stepEvent (fun seen ev =>
    match ev with | .scrollTo id _ => (seen.push id, none) | _ => (seen, none))
    (.pointerButton 6200 512 0x110 true)
  unless rtModalSbPressed.app.isEmpty && rtModalSbPressed.activeScrollbarDrag.isNone do
    throw (IO.userError "Wave 6 Muse-H1 modal trap leaked background scrollbar capture")
  let dragExt : Runtime.ScrollbarDragState := {
    regionId := 1, grabOffsetSub := grab0, lastPy := 2859, geom := g12800, lastDispatchedOffset := some 6400 }
  let some dragExtRebased := Runtime.reconcileScrollbarDrag (some dragExt)
    [{ id := 1, bounds := bounds100, limitY := 12800, offsetY := 12800 }]
    | throw (IO.userError "expected external-offset rebased drag")
  unless dragExtRebased.geom.offsetForThumbTop (2923 - dragExtRebased.grabOffsetSub) == 12800 do
    throw (IO.userError "Wave 6 Q6-9 external offset jump reversed drag")
  let mut rtOsc : Runtime.RuntimeState Unit := {
    app := (), wayland := { headless := true, pendingW := 100, pendingH := 100, scale120 := 120 }
    vulkan := ← Vulkan.initVulkan 100 100
    lastPointerSub := some (10 * 64, 10 * 64)
    damage := some ⟨0, 0, 100, 100⟩ }
  for _ in [0:4] do
    rtOsc ← Runtime.stepFrame rtOsc (fun _ _ => ((), none)) fun st =>
      let regs := if st.hoveredEntity.isNone then [(103, ⟨0, 0, 40 * 64, 40 * 64⟩)] else []
      pure (st.atlas, 0x282828FF, #[], regs, [103])
  Vulkan.shutdownVulkan rtOsc.vulkan
  unless rtOsc.quiescentSkips ≥ 2 && !needsRedraw rtOsc.damage do
    throw (IO.userError s!"Wave 6 Q6-8 hover-mutating view oscillated: skips={rtOsc.quiescentSkips}")
  IO.println "lean-ui self-test: Wave 6 modal traps, graphemes, URL wrap, RTL caret, scrollbar rebase & alpha shadow blur"

/-- Compare every intermediate recency ordering and lookup to the existing list model.
The short hash space also exercises collisions and replacing a value at an existing hash. -/
def indexedLruSelfTest : IO Unit := do
  let hashKey := fun (n : Nat) => (n % 11).toUInt64
  for cap in [0, 1, 2, 8, 1024, 4096] do
    let mut model : LeanUI.V2.LruCache Nat := { cap }
    let mut actual : IndexedLru Nat := { cap }
    for i in [:256] do
      let k := (i * 7 + i / 3) % 31
      if i % 4 == 0 then
        model := model.touch hashKey k
        actual := actual.touch hashKey k
      else
        model := model.insert hashKey k i
        actual := actual.insert hashKey k i
      unless actual.entries == model.entries do
        throw <| IO.userError s!"LRU order differs at cap {cap}, step {i}"
      for j in [:13] do
        unless actual.lookup hashKey j == model.lookup hashKey j do
          throw <| IO.userError s!"LRU lookup differs at cap {cap}, step {i}, key {j}"
    let smaller := cap / 2
    let shrunk := ({ actual with cap := smaller }).insert hashKey 7 42
    let expected := ({ model with cap := smaller }).insert hashKey 7 42
    unless shrunk.entries == expected.entries do
      throw <| IO.userError s!"LRU shrink differs at cap {smaller}"

/-- `Prim.image`: CPU texels land exactly at 1:1,
    rounded corners and clips cut them, slot 0 only, a missing image keeps the placeholder, and the
    Vulkan readback matches the CPU frame within 2 levels, including a 1200×1000 image larger than
    the 4 MiB staging buffer and a re-upload after a generation change. -/
def imageTextureSelfTest : IO Unit := do
  let check (cond : Bool) (msg : String) : IO Unit := do
    unless cond do throw (IO.userError s!"image texture: {msg}")
  let mkImage (w h gen : Nat) (tint : Nat) : RasterImage := Id.run do
    let mut px := ByteArray.emptyWithCapacity (w * h * 4)
    for y in [:h] do
      for x in [:w] do
        -- Premultiplied: the lower-right quarter is half transparent.
        let a := if x ≥ w / 2 && y ≥ h / 2 then 128 else 255
        let c (v : Nat) : UInt8 := ((v % 256) * a / 255).toUInt8
        px := px.push (c (x * 4 + tint)) |>.push (c (y * 5)) |>.push (c (128 + tint)) |>.push a.toUInt8
    return { width := w, height := h, rgba := px, generation := gen }
  let pxAt (fb : ByteArray) (w x y : Nat) : UInt8 × UInt8 × UInt8 × UInt8 :=
    let i := (y * w + x) * 4
    (fb.get! i, fb.get! (i + 1), fb.get! (i + 2), fb.get! (i + 3))
  let texel (img : RasterImage) (x y : Nat) := pxAt img.rgba img.width x y
  let (vw, vh) := (200, 140)
  let atlas : Text.GlyphAtlasCache := { pageWidth := 1024, pageHeight := 1024, pad := 1 }
  let scene (gen : Nat) : Scene := #[
    .quad ⟨0, 0, 200, 140⟩ 0x203040FF 0 0 0,
    .image 0 ⟨0, 0, 0, 0⟩ ⟨10, 10, 64, 48⟩ 8 gen,
    .image 0 ⟨16, 8, 32, 24⟩ ⟨90, 10, 64, 48⟩ 6 gen,
    .clipPush ⟨20, 80, 30, 30⟩,
    .image 0 ⟨0, 0, 0, 0⟩ ⟨10, 70, 64, 48⟩ 0 gen,
    .clipPop,
    .image 1 ⟨0, 0, 0, 0⟩ ⟨120, 80, 40, 40⟩ 0 gen]
  let img1 := mkImage 64 48 1 0
  let (fb, _) := Vulkan.rasterizeScene vw vh 0 atlas (scene 1) #[img1]
  -- 1:1 mapping samples exactly on texel centres, so bilinear agrees with the source texel.
  check (pxAt fb vw (10 + 20) (10 + 20) == texel img1 20 20) "1:1 texel"
  check (pxAt fb vw 10 10 == (0x20, 0x30, 0x40, 0xFF)) "rounded corner keeps the background"
  check (pxAt fb vw 15 90 == (0x20, 0x30, 0x40, 0xFF)) "clip cuts the image"
  check (pxAt fb vw 25 85 == texel img1 15 15) "inside the clip"
  check (pxAt fb vw 130 90 == (0xC8, 0xD2, 0xE6, 0xFF)) "slot 1 keeps the placeholder"
  let (fbNone, _) := Vulkan.rasterizeScene vw vh 0 atlas (scene 1)
  check (pxAt fbNone vw 40 30 == (0xC8, 0xD2, 0xE6, 0xFF)) "no image keeps the placeholder"
  -- Large image: only its top-left corner is shown, 1:1 (texel centres, so bilinear is exact).
  let big := mkImage 1200 1000 3 40
  let bigScene : Scene := #[.image 0 ⟨1100, 900, 100, 100⟩ ⟨50, 20, 100, 100⟩ 0 3]
  let (fbBig, _) := Vulkan.rasterizeScene vw vh 0 atlas bigScene #[big]
  check (pxAt fbBig vw 60 30 == texel big 1110 910) "large image texel"
  check (pxAt (Vulkan.rasterizeScene vw vh 0 atlas #[.image 0 ⟨500, 500, 10, 10⟩ ⟨10, 10, 20, 20⟩ 0 1] #[img1]).1 vw 15 15
    == (0xC8, 0xD2, 0xE6, 0xFF)) "a source outside the image draws the placeholder"
  -- Glyph-atlas copies and the image upload share the staging buffer in one command buffer.
  let maskPage (salt : Nat) : Text.AtlasPageBuffer := Id.run do
    let mut px := ByteArray.emptyWithCapacity (64 * 64 * 4)
    for i in [:64 * 64] do px := px.push 255 |>.push 255 |>.push 255 |>.push ((i * 7 + salt) % 256).toUInt8
    return { atlas := { width := 64, height := 64 }, rgba := px }
  let maskAtlas (gen : UInt64) : Text.GlyphAtlasCache :=
    { atlas with pages := #[maskPage gen.toNat], generation := gen }
  let withMask (sc : Scene) : Scene := sc.push (.mask 0 ⟨0, 0, 64, 64⟩ ⟨130, 70, 64, 64⟩ 0xFFFFFFFF)
  -- Nearest sampling at non-integer scales (3:2 up, 2:3 down) on a high-contrast gradient, a
  -- source with a negative origin (clipped to the image), and one outside it (placeholder).
  let scaled : Scene := #[.image 0 ⟨0, 0, 64, 48⟩ ⟨5, 5, 96, 72⟩ 0 1, .image 0 ⟨0, 0, 64, 48⟩ ⟨110, 5, 43, 32⟩ 4 1,
    .image 0 ⟨-10, -6, 40, 30⟩ ⟨5, 90, 45, 33⟩ 3 1, .image 0 ⟨500, 500, 10, 10⟩ ⟨160, 90, 20, 20⟩ 0 1]
  -- A scale beyond the shader's 32-bit sampling arithmetic draws the placeholder on both paths
  -- (16384 texels enlarged 8× and clipped, `RasterImage.scaleFits`).
  let wide : RasterImage := { width := 16384, height := 1, rgba := ByteArray.mk (Array.replicate (16384 * 4) 200), generation := 9 }
  let tooWide : Scene := #[.image 0 ⟨0, 0, 0, 0⟩ ⟨-65536, 10, 131072, 20⟩ 0 9]
  -- Destinations the GPU cannot compute exactly in float32 (`RasterImage.dstFits`, 2^22) are drawn
  -- by neither renderer: edges past the bound (float rounding growing or shrinking the quad, on
  -- both axes) and dimensions past it straddling zero.
  let farLeft : Scene := #[.image 0 ⟨2, 0, 2, 1⟩ ⟨-536870890, 30, 536870911, 20⟩ 0 1,
    .image 0 ⟨2, 0, 2, 1⟩ ⟨-536870910, 60, 536870911, 20⟩ 0 1,
    .image 0 ⟨0, 2, 1, 2⟩ ⟨100, -536870910, 20, 536870911⟩ 0 1,
    .image 0 ⟨0, 2, 1, 2⟩ ⟨130, -536870890, 20, 536870911⟩ 0 1,
    .image 0 ⟨0, 0, 1, 1⟩ ⟨-16777216, 90, 16777217, 20⟩ 0 1,
    .image 0 ⟨0, 0, 1, 1⟩ ⟨160, -16777216, 20, 16777217⟩ 0 1]
  let (farFb, _) := Vulkan.rasterizeScene vw vh 0 atlas farLeft #[mkImage 4 4 1 0]
  check ([(0, 40), (0, 70), (105, 0), (135, 0), (0, 100), (165, 0)].all fun (x, y) => pxAt farFb vw x y == (0, 0, 0, 0))
    "a destination beyond float32's exact range is not drawn"
  -- Huge destinations inside it are drawn, exactly and by both.
  let bigDst : Scene := #[.image 0 ⟨0, 0, 64, 48⟩ ⟨-4000000, 60, 4000040, 30⟩ 0 1,
    .image 0 ⟨0, 0, 64, 48⟩ ⟨150, -4000000, 30, 4000040⟩ 0 1]
  let (bigFb, _) := Vulkan.rasterizeScene vw vh 0 atlas bigDst #[img1]
  -- (20, 70) is 20px from the right edge of a 4000040-wide dest (last source column, fy = 76
  -- between rows 16 and 17) and (160, 20) is 20px from the bottom of a 4000040-tall dest (last
  -- source row, fx = 230 between columns 21 and 22). Both stay exact at this magnitude.
  check (pxAt bigFb vw 20 70 == (252, 81, 128, 255) && pxAt bigFb vw 160 20 == (87, 235, 128, 255))
    "huge destinations inside the bound are drawn with the right texels"
  -- Odd sizes with radii (both SDF branches), and a radius past the SDF's integer range, clamped to
  -- `RasterImage.maxRadius` by both renderers: the corner stays transparent.
  let rounded : Scene := #[.image 0 ⟨0, 0, 0, 0⟩ ⟨3, 4, 63, 47⟩ 9 1, .image 0 ⟨5, 3, 31, 17⟩ ⟨70, 2, 101, 33⟩ 40 1,
    .image 0 ⟨0, 0, 64, 48⟩ ⟨20, 60, 45, 45⟩ 22 1]
  let hugeRadius : Scene := #[.image 0 ⟨0, 0, 1, 1⟩ ⟨0, 0, 10002, 10002⟩ 5000 1]
  -- A partially covered corner pixel at the largest radius: the fourth-power SDF branch needs an
  -- exact integer square root of a ~2^60 sum.
  let maxRadiusEdge : Scene := #[.image 0 ⟨0, 0, 1, 1⟩ ⟨-1617, 0, 10002, 10002⟩ 2048 1]
  -- A circle cap whose exact root (4160) float32 squares confuse with 4161: pixel (211, 4) of a
  -- 520×520 destination with radius 260, shifted 100 px left. The cap's radius is inset by 0.5 px so
  -- its AA ramp stays inside the destination, which leaves this pixel just under half covered.
  let circleCap : Scene := #[.image 0 ⟨0, 0, 1, 1⟩ ⟨-100, 0, 520, 520⟩ 260 1]
  check (pxAt (Vulkan.rasterizeScene vw vh 0 atlas hugeRadius #[img1]).1 vw 0 0 == (0, 0, 0, 0))
    "a huge radius leaves the corner transparent"
  -- An image inside nested opacity layers under a clip with a non-zero origin.
  let clippedDisjoint : Scene := #[.quad ⟨0, 0, 200, 140⟩ 0x203040FF 0 0 0, .clipPush ⟨10, 10, 30, 40⟩, .quad ⟨10, 10, 80, 40⟩ 0xE05D5DFF 0 0 0, .clipPop, .quad ⟨120, 10, 40, 40⟩ 0x199E70FF 0 0 0]
  let layered : Scene := #[.quad ⟨0, 0, 200, 140⟩ 0x203040FF 0 0 0, .clipPush ⟨30, 20, 100, 80⟩,
    .layerPush 200, .layerPush 180, .image 0 ⟨0, 0, 0, 0⟩ ⟨40, 30, 64, 48⟩ 6 1, .layerPop, .layerPop, .clipPop]
  check (pxAt (Vulkan.rasterizeScene vw vh 0 atlas tooWide #[wide]).1 vw 0 15 == (0xC8, 0xD2, 0xE6, 0xFF))
    "an enlargement beyond 32-bit sampling draws the placeholder"
  -- Incremental atlas upload (dirty rects, same generation) together with a new image.
  let editedPage : Text.AtlasPageBuffer := Id.run do
    let base := maskPage 2
    let mut px := base.rgba
    for y in [8 : 24] do
      for x in [8 : 32] do px := px.set! ((y * 64 + x) * 4 + 3) ((x * 11 + y * 3) % 256).toUInt8
    return { base with rgba := px }
  let maskAtlasDirty : Text.GlyphAtlasCache :=
    { maskAtlas 2 with pages := #[editedPage], gpuDirtyRects := #[(0, ⟨8, 8, 24, 16⟩)] }
  let rbRes ← Vk.createOffscreenReadback false true
  if let .error e := rbRes then IO.println s!"lean-ui self-test: offscreen Vulkan device unavailable: {e}"
  if let .ok rb0 := rbRes then
    let rbRef ← IO.mkRef rb0
    try
      for (label, ac, sc, imgs) in [("frame", atlas, scene 1, #[img1]), ("new generation", atlas, scene 2, #[mkImage 64 48 2 60]),
          ("large", atlas, bigScene, #[big]), ("none", atlas, scene 1, #[]),
          ("atlas + image", maskAtlas 1, withMask (scene 3), #[mkImage 64 48 3 20]),
          ("dirty atlas + new image", maskAtlas 2, withMask (scene 4), #[mkImage 64 48 4 90]),
          ("incremental atlas + new image", maskAtlasDirty, withMask (scene 5), #[mkImage 64 48 5 110]),
          ("non-integer scales and clipped sources", atlas, scaled, #[img1]),
          ("scale beyond 32-bit sampling", atlas, tooWide, #[wide]),
          ("destinations beyond float32's exact range", atlas, farLeft, #[mkImage 4 4 1 0]),
          ("huge destinations inside it", atlas, bigDst, #[img1]),
          ("nested opacity layers under a clip", atlas, layered, #[img1]),
          ("odd sizes with radii", atlas, rounded, #[img1]),
          ("radius past the SDF's integer range", atlas, hugeRadius, #[img1]),
          ("partial coverage at the largest radius", atlas, maxRadiusEdge, #[mkImage 1 1 1 0]),
          ("circle cap at an inexact float32 square", atlas, circleCap, #[mkImage 1 1 1 0]),
          ("clipped disjoint adjacent quads", atlas, clippedDisjoint, #[])] do
        let (cpuFb, _) := Vulkan.rasterizeScene vw vh 0 ac sc imgs
        let (rb', res) ← Vk.renderOffscreenInstanced (← rbRef.get) vw vh 0 ac sc (images := imgs)
        rbRef.set rb'
        match res with
        | .error e => throw (IO.userError s!"image texture: GPU readback failed ({label}): {e}")
        | .ok gpuFb =>
          let mut maxD := 0
          for i in [:min cpuFb.size gpuFb.size] do
            let x := (cpuFb.get! i).toNat
            let y := (gpuFb.get! i).toNat
            maxD := max maxD (if x ≥ y then x - y else y - x)
          check (cpuFb.size == gpuFb.size && maxD ≤ 2) s!"CPU vs GPU delta {maxD} ({label})"
      IO.println "lean-ui self-test: image texture: CPU vs GPU readback within 2 levels (17 cases)"
      -- Zero copy: the GPU imports a DMA-BUF (a LINEAR memfd here, which lavapipe accepts) with no
      -- CPU pixels at all, and must draw what the CPU draws from the same bytes. XB24's padding
      -- byte must read as opaque.
      if (← rbRef.get).dev.hasDmabufImport then
        -- The modifier query behind every explicit-modifier import (reported: the spec does not
        -- promise a sampleable LINEAR, and an import without it degrades on its own).
        let mods ← Vk.drmFormatModifiers (← rbRef.get).dev Vk.VK_FORMAT_B8G8R8A8_UNORM
        if (← rbRef.get).dev.hasDrmModifiers then
          IO.println s!"lean-ui self-test: image texture: {mods.size} DRM modifiers for B8G8R8A8, sampleable LINEAR: {mods.any fun (m, planes, feats) => m == 0 && planes == 1 && feats &&& 1 != 0}"
        let solid := mkImage 64 48 7 30
        let mut padded := ByteArray.emptyWithCapacity solid.rgba.size
        for i in [:solid.rgba.size] do
          padded := padded.push (if i % 4 == 3 then 17 else solid.rgba.get! i)
        let half := mkImage 64 48 8 70
        let mut solidPx := solid.rgba
        for i in [:64 * 48] do solidPx := solidPx.set! (i * 4 + 3) 255
        let solidRef : RasterImage := { solid with rgba := solidPx }
        -- AR24 (B,G,R,A bytes) with rows 268 bytes apart: no driver pitch, so the import fails and
        -- the buffer is read and uploaded instead of showing the placeholder.
        let mut oddPitch := ByteArray.emptyWithCapacity (268 * 48)
        for y in [:48] do
          for x in [:64] do
            let i := (y * 64 + x) * 4
            for c in [2, 1, 0, 3] do oddPitch := oddPitch.push (half.rgba.get! (i + c))
          for _ in [:12] do oddPitch := oddPitch.push 0xEE
        -- A tiled buffer lavapipe cannot import, right after an imported one: the placeholder on both
        -- renderers, and the imported texture goes back to FOREIGN.
        let tiledRef : RasterImage := { half with generation := 71 }
        for (label, fourcc, bytes, ref, pitch, modifier) in [("AB24", (0x34324241 : UInt32), half.rgba, half, 64 * 4, (0 : UInt64)),
            ("XB24", (0x34324258 : UInt32), padded, solidRef, 64 * 4, 0),
            -- A modifier of an unassigned vendor (0xf0, bits 56-63): no device lists it, with or
            -- without the modifier extension, so the import is refused before vkCreateImage.
            ("tiled, not importable, after an import", (0x34324241 : UInt32), half.rgba, tiledRef, 64 * 4, 0xf000000000000001),
            ("AB24 again", (0x34324241 : UInt32), half.rgba, half, 64 * 4, 0),
            -- No image at all after an import (`modifier` 1 marks it): the placeholder again.
            ("no image after an import", (0x34324241 : UInt32), half.rgba, tiledRef, 64 * 4, 1),
            ("AR24 at a pitch the driver rejects", (0x34325241 : UInt32), oddPitch, half, 268, 0)] do
          let fd ← FFI.memfdFromBytes bytes
          try
            let dmabuf : DmabufImage := { fourcc := fourcc, modifier := modifier, planes := #[(fd, 0, pitch.toUInt32)] }
            let dm : RasterImage :=
              { width := 64, height := 48, rgba := ByteArray.empty, generation := ref.generation, dmabuf := some dmabuf }
            let sc := scene ref.generation
            let (cpuFb, _) := Vulkan.rasterizeScene vw vh 0 atlas sc (if modifier != 0 then #[] else #[ref])
            let (rb', res) ← Vk.renderOffscreenInstanced (← rbRef.get) vw vh 0 atlas sc
              (images := if modifier == 1 then #[] else #[dm])
            rbRef.set rb'
            -- Zero-copy, not the CPU read of a LINEAR buffer: only lavapipe imports a memfd as a
            -- DMA-BUF; hardware GPUs reject memfd and fall back to the LINEAR CPU read, so assert
            -- positive zero-copy import on CPU devices or when `LEANUI_REQUIRE_DMABUF=1`.
            let assertImport := rb0.dev.deviceType == Vk.VK_PHYSICAL_DEVICE_TYPE_CPU ||
              (← IO.getEnv "LEANUI_REQUIRE_DMABUF") == some "1"
            let wantImported := label == "AB24" || label == "XB24" || label == "AB24 again"
            let mustReject := modifier != 0
            -- Mesa 26.3+ lavapipe accepts 4-byte-aligned linear pitches (268) via zero-copy
            -- DMA-BUF import, whereas older Mesa rejects them and falls back to CPU upload.
            if (assertImport && wantImported) || mustReject then
              check (rb'.pipe.imageImported == wantImported)
                s!"DMA-BUF {label}: imported {rb'.pipe.imageImported}, expected {wantImported}"
            match res with
            | .error e => throw (IO.userError s!"image texture: DMA-BUF render failed ({label}): {e}")
            | .ok gpuFb =>
              -- Imported texels match exactly on lavapipe (≤ 1 LSB on hardware GPUs); the
              -- placeholder's SDF edges within the usual 2.
              let mut maxD := 0
              for i in [:min cpuFb.size gpuFb.size] do
                let x := (cpuFb.get! i).toNat
                let y := (gpuFb.get! i).toNat
                maxD := max maxD (if x ≥ y then x - y else y - x)
              let tol := if modifier != 0 then 2 else if rb0.dev.deviceType == Vk.VK_PHYSICAL_DEVICE_TYPE_CPU then 0 else 1
              check (cpuFb.size == gpuFb.size && maxD ≤ tol)
                s!"DMA-BUF {label} differs from the CPU frame (delta {maxD})"
          finally
            FFI.fdClose fd
        IO.println "lean-ui self-test: image texture: DMA-BUF imports match the CPU frame (6 cases)"
      else if (← IO.getEnv "LEANUI_REQUIRE_DMABUF") == some "1" then
        throw (IO.userError "image texture: DMA-BUF import unavailable on this Vulkan device")
      else
        IO.println "lean-ui self-test: image texture: DMA-BUF import unavailable on this Vulkan device, skipped"
    finally
      Vk.destroyOffscreenReadback (← rbRef.get)
    LeanUI.RetainedTests.run
  else if (← IO.getEnv "LEANUI_REQUIRE_GPU") == some "1" then
    throw (IO.userError "image texture: no Vulkan device for the GPU readback")
  else
    IO.println "lean-ui self-test: image texture: no Vulkan device, GPU readback skipped"

def wave7KitComposerCacheSelfTest : IO Unit := do
  -- W7-0: Opening CommandPalette (`paletteCardHitId = 910000`) auto-focuses 910000 & delivers `.text`
  -- even without `externalTextFocus` (and even after Tab moves focus onto row `910100`).
  let pal0 := ({} : Kit.CommandPalette.PaletteState).openFresh
  let palTrap : List (List EntityId) :=
    [[Kit.CommandPalette.paletteCardHitId, Kit.CommandPalette.paletteRowHitBase]]
  let onPal : Runtime.RuntimeState Kit.CommandPalette.PaletteState →
      Kit.CommandPalette.PaletteState → Event → Kit.CommandPalette.PaletteState × Damage :=
    fun _ st ev =>
      match ev with
      | .text s => (st.insertText s, some ⟨0, 0, 100, 100⟩)
      | _ => (st, none)
  let rtPal0 : Runtime.RuntimeState Kit.CommandPalette.PaletteState := {
    app := pal0
    focus := { owner := some 1, traps := [] }
    focusableOrder := [1, Kit.CommandPalette.paletteCardHitId, Kit.CommandPalette.paletteRowHitBase] }
  let rtPal1 := Runtime.applyEventBatch rtPal0 #[.text "f", .key 0xff09 0 .pressed, .text "x"]
    onPal (focusTraps := fun _ => palTrap)
  unless rtPal1.app.query == "fx" do
    throw (IO.userError s!"Wave 7 W7-0 CommandPalette dropped printable text: query={reprStr rtPal1.app.query}")
  -- W7-1: `ComposerBuffer.doubleClickSpan` collapses on empty trailing line after `"hello\n"` & preserves graphemes.
  let dcTrail := Widgets.ComposerBuffer.doubleClickSpan "hello\n".toList.toArray 6
  let dcAccent := Widgets.ComposerBuffer.doubleClickSpan "cafe\u0301 world".toList.toArray 3
  let dcPunctComb := Widgets.ComposerBuffer.doubleClickSpan "-\u0301a".toList.toArray 2
  unless dcTrail == (none, 6) && dcAccent == (some 0, 5) && dcPunctComb == (some 2, 3) do
    throw (IO.userError s!"Wave 7 W7-1 doubleClickSpan mismatch: trail={reprStr dcTrail} accent={reprStr dcAccent} pc={reprStr dcPunctComb}")
  -- W7-2: `ComposerBuffer.dragTo` scrolls manual `wheelTop` (`90px`) when dragging above (`60px`) or below (`110px`).
  let lines15 := String.intercalate "\n" ((List.range 15).map fun i => s!"line {i}")
  let rows15 : List EditorRow := (List.range 15).map fun i =>
    let start := i * 7
    { start := start, stops := [(start, 0), (start + 6, pxToSub 42)], top := i * pxToSub 20, height := pxToSub 20 }
  let bufScrolled : Widgets.ComposerBuffer := {
    text := lines15, cursorOffset := 40, selectionAnchor := some 40,
    maxPillLines := 5, wheelTop := some (pxToSub 90) }
  let dragAbove := bufScrolled.dragTo rows15 0 (pxToSub 72)
  let dragBelow := bufScrolled.dragTo rows15 0 (pxToSub 198)
  unless dragAbove.wheelTop == some (pxToSub 60) && dragBelow.wheelTop == some (pxToSub 110) do
    throw (IO.userError s!"Wave 7 W7-2 dragTo wheelTop failed: above={reprStr dragAbove.wheelTop} below={reprStr dragBelow.wheelTop}")
  -- W7-3a: `InlineRenameState.clickAtPx` lands on UAX #29 grapheme boundaries & proportional stops.
  let irAcc := (Kit.SidebarTree.InlineRenameState.start "r" "cafe\u0301").clickAtPx 34
  let irFam0 := (Kit.SidebarTree.InlineRenameState.start "r" "👨‍👩‍👧‍👦").clickAtPx 13
  let irFam7 := (Kit.SidebarTree.InlineRenameState.start "r" "👨‍👩‍👧‍👦").clickAtPx 48
  let irProp34 := (Kit.SidebarTree.InlineRenameState.start "r" "iiiiiiWWWW").clickAtPx 34
  let irProp48 := (Kit.SidebarTree.InlineRenameState.start "r" "iiiiiiWWWW").clickAtPx 48
  unless irAcc.cursor == 5 && irFam0.cursor == 0 && irFam7.cursor == 7 &&
      irProp34.cursor == 7 && irProp48.cursor == 8 do
    throw (IO.userError s!"Wave 7 W7-3a rename clickAtPx mismatch: {(irAcc.cursor, irFam0.cursor, irFam7.cursor, irProp34.cursor, irProp48.cursor)}")
  -- W7-3b: Tall `ContextMenu` clamps inside 820x540 (`bottom <= 536`) & preserves Down anchor after pointer-leave.
  let items25 := ((List.range 25).map fun i => Kit.ContextMenu.MenuItem.action s!"a{i}" s!"Item {i}").toArray
  let cmTall : Kit.ContextMenu.ContextMenuState := { x := 700, y := 400, items := items25 }
  let rTall := Kit.ContextMenu.primaryRect cmTall 820 540
  let cmSub : Kit.ContextMenu.ContextMenuState := {
    x := 100, y := 100
    items := #[Kit.ContextMenu.MenuItem.action "a" "A",
               Kit.ContextMenu.MenuItem.folderSubmenu "p" "P" #[Kit.ContextMenu.MenuItem.action "c" "C"],
               Kit.ContextMenu.MenuItem.action "b" "B"]
    hovered := none, subOpen := some 1, inSub := false }
  let (cmDown, _) := Kit.ContextMenu.onKey cmSub 0xff54
  unless rTall.y >= 4 && rTall.bottom <= 536 && cmDown.bind (·.hovered) == some 2 do
    throw (IO.userError s!"Wave 7 W7-3b ContextMenu clamp/key failed: rect={reprStr rTall} hov={reprStr (cmDown.bind (·.hovered))}")
  -- W7-4: `Layout.hashLayoutNode` / `layoutWithCache` distinguishes box height changes & 1-run text changes.
  let parentStyle := BoxStyle.row 0 |>.withAlign .start
  let boxA : LayoutNode := .box none parentStyle [.box none (BoxStyle.row 0 |>.withFixedSize (pxToSub 100) (pxToSub 20)) []]
  let boxB : LayoutNode := .box none parentStyle [.box none (BoxStyle.row 0 |>.withFixedSize (pxToSub 100) (pxToSub 90)) []]
  let (_, cBox1) := layoutWithCache {} 192 none 0 (pxToSub 800) (pxToSub 600) boxA
  let (resBoxB, cBox2) := layoutWithCache cBox1 192 none 0 (pxToSub 800) (pxToSub 600) boxB
  let txtA : LayoutNode := .box none parentStyle [.text none (BoxStyle.row 0) (pxToSub 20) [Widgets.composerSynthRun {} "Hi"]]
  let txtB : LayoutNode := .box none parentStyle [.text none (BoxStyle.row 0) (pxToSub 20) [Widgets.composerSynthRun {} "Longer label text"]]
  let (_, cTxt1) := layoutWithCache {} 192 none 0 (pxToSub 800) (pxToSub 600) txtA
  let (resTxtB, cTxt2) := layoutWithCache cTxt1 192 none 0 (pxToSub 800) (pxToSub 600) txtB
  unless cBox2.hits == 0 && resBoxB.children.head!.rectSub.h == Int.ofNat (pxToSub 90) &&
      cTxt2.hits == 0 && resTxtB.children.head!.rectSub.w > Int.ofNat (pxToSub 50) do
    throw (IO.userError "Wave 7 W7-4 LayoutCache returned stale geometry on changed box height or text run")
  IO.println "lean-ui self-test: Wave 7 modal palette text, doubleClick, drag scroll, rename stops, menu clamp & layout cache"

/-- Wave 8 (`W8-1..W8-4`) executable regression tests for OpenType feature/resolvedMap caching,
multi-run ellipsis clipping, horizontal caret windowing, and clipboard CRLF/vertical-nav reliability. -/
def wave8ShaperPasteNavSelfTest : IO Unit := do
  -- W8-1: OpenType `features` participate in `ShapedRunKey` (`shapedRuns` LRU) & `ResolvedRunKey` (`resolvedMap`),
  -- and `resolvedMap` hits re-apply `style` (`color`/`underline`) without stale style bleed.
  let fonts ← Kit.Shaper.KitFontBank.openDefault
  try
    let monoStyleA : TextStyle := {
      role := .monoCode, monospace := true, tabularNums := true, ligatures := true,
      sizeSub := pxToSub 12, lineHeightSub := pxToSub 18, color := 0xCCCCCCFF, underline := false }
    let monoStyleB : TextStyle := { monoStyleA with color := 0xFF3366FF, underline := true }
    let face := fonts.faceFor monoStyleA
    let hKeyA := Text.hashShapedRunKey
      { fontId := face.fontId.toUInt32, sizeSub := 1152, text := "-> 42", features := "tnum,calt,liga" }
    let hKeyB := Text.hashShapedRunKey
      { fontId := face.fontId.toUInt32, sizeSub := 1152, text := "-> 42", features := "tnum,-liga,-calt" }
    let (ac1, rs1) ← Kit.Shaper.shapeKitTextRun {} face 192 monoStyleA "tnum,calt,liga" "-> 42"
    let (ac2, rs2) ← Kit.Shaper.shapeKitTextRun ac1 face 192 monoStyleB "tnum,calt,liga" "-> 42"
    let (ac3, rs3) ← Kit.Shaper.shapeKitTextRun ac2 face 192 monoStyleA "tnum,-liga,-calt" "-> 42"
    unless hKeyA != hKeyB &&
        ac1.resolvedMap.size == 1 &&
        ac2.resolvedMap.size == 1 &&
        ac2.shapeHits > ac1.shapeHits &&
        rs2.head?.map (·.style.color) == some 0xFF3366FF &&
        rs2.head?.map (·.style.underline) == some true &&
        rs2.head?.map (·.glyphs) == rs1.head?.map (·.glyphs) &&
        ac3.resolvedMap.size == 2 &&
        ac3.shapeMisses > ac2.shapeMisses &&
        !rs3.isEmpty do
      throw (IO.userError s!"Wave 8 W8-1 shaper feature/resolvedMap check failed: rmap=({ac1.resolvedMap.size},{ac2.resolvedMap.size},{ac3.resolvedMap.size}) hits=({ac1.shapeHits},{ac2.shapeHits}) misses=({ac1.shapeMisses},{ac2.shapeMisses},{ac3.shapeMisses})")
  finally
    fonts.close
  -- W8-2: Multi-run `clipInlineRunsEllipsis` retains full prefix runs before truncating overflowing run #2.
  let mkG (adv cid : Nat) : ShapedGlyph := { glyphId := cid, cluster := cid, xAdvance := adv }
  let rPref : InlineRun := { glyphs := [mkG 20 1, mkG 20 2], style := { weight := 600 } }
  let rVal : InlineRun := { glyphs := [mkG 25 3, mkG 25 4, mkG 25 5, mkG 25 6], style := {} }
  let rEll : InlineRun := { glyphs := [mkG 10 99], style := {} }
  let clipped := Kit.Shaper.clipInlineRunsEllipsis 100 #[rPref, rVal] [rEll]
  let clippedW := clipped.foldl (fun n r => n + r.glyphs.foldl (fun m g => m + g.xAdvance) 0) 0
  unless clipped.size == 3 && clippedW == 100 && clipped[0]!.glyphs.length == 2 && clipped[1]!.glyphs.length == 2 do
    throw (IO.userError s!"Wave 8 W8-2 multi-run clipInlineRunsEllipsis failed: size={clipped.size} w={clippedW}")
  -- W8-3: Long-input horizontal windowing in `CommandPalette` and `InlineRenameState` keeps caret visible & grapheme-aligned.
  let longZwj := "prefix-" ++ String.intercalate "" (List.replicate 30 "👨‍👩‍👧‍👦")
  let zArr := longZwj.toList.toArray
  let (palStart, palEll) := Kit.CommandPalette.paletteVisibleTailStart zArr (pxToSub 452) 0
  let (renStart, renEnd, renEll) :=
    Kit.SidebarTree.InlineRenameState.renameVisibleWindow zArr zArr.size (pxToSub 148) 0 7
  unless palEll && isGraphemeBoundaryAt zArr palStart &&
      renEll && renEnd == zArr.size && isGraphemeBoundaryAt zArr renStart do
    throw (IO.userError s!"Wave 8 W8-3 windowing failed: pal=({palStart},{palEll}) ren=({renStart},{renEnd},{renEll})")
  -- W8-4: Clipboard `\r\n`/`\r`/`\t`/control paste normalization & `Up`/`Down`/`Ctrl+U` navigation.
  let pasted := ({} : Widgets.ComposerBuffer).insertTextReplacingSelection "a\r\nb\rc\td\u007F"
  unless pasted.text == "a\nb\nc    d" && pasted.lineCount == 3 do
    throw (IO.userError s!"Wave 8 W8-4a paste normalization failed: text={reprStr pasted.text} lines={pasted.lineCount}")
  let rowsG : List EditorRow := [
    { start := 0, stops := [(0, 0), (3, pxToSub 21), (4, pxToSub 28), (5, pxToSub 35)], top := 0, height := pxToSub 18 },
    { start := 6, stops := [(6, 0), (10, pxToSub 28), (11, pxToSub 35)], top := pxToSub 18, height := pxToSub 18 }
  ]
  let upG := (({ text := "cafe\u0301\nworld", cursorOffset := 10, wheelTop := some (pxToSub 18) } : Widgets.ComposerBuffer).editKey?
    0xff52 0 rowsG).getD {}
  let ctrlUBuf := (({ text := "first\nsecond world", cursorOffset := 13 } : Widgets.ComposerBuffer).editKey?
    0x75 2).getD {}
  unless upG.cursorOffset == 3 && upG.wheelTop == some 0 && ctrlUBuf.text == "first\nworld" && ctrlUBuf.cursorOffset == 6 do
    throw (IO.userError s!"Wave 8 W8-4b vertical/line nav failed: upCur={upG.cursorOffset} wheel={reprStr upG.wheelTop} ctrlU={reprStr ctrlUBuf.text}")
  -- W8-5: Wayland `wl_seat.capabilities` hotplug releases dead pointer/keyboard proxies & resets hover/compose/modifiers.
  let wlHot0 : Wayland.WaylandClient := {
    headless := true
    window := { pointer := 77, keyboard := 88, cursorDevice := 11, pointerHold := 22 }
    enterSerial := some 5
    xkbComposing := true
    pressedKeysyms := [(30, 0x61)]
    repeatKey := some { key := 30, keysym := 0x61, mods := 0, utf8 := "a", nextMs := 200 }
  }
  let seatDropEv : Wayland.WlWireEvent := {
    tag := Wayland.tagSeat, proxy := 0, opcode := 0, args := #[.uint 0]
  }
  let (wlHot1, hotEvs) ← Wayland.stepWireEvent wlHot0 seatDropEv 100
  let replugPlan := planSeatCapabilities 3 (wlHot1.window.pointer != 0) (wlHot1.window.keyboard != 0) false false
  unless wlHot1.window.pointer == 0 && wlHot1.window.keyboard == 0 &&
      wlHot1.enterSerial.isNone && !wlHot1.xkbComposing && wlHot1.repeatKey.isNone &&
      hotEvs.size == 3 && replugPlan.acquirePointer && replugPlan.acquireKeyboard do
    throw (IO.userError s!"Wave 8 W8-5 seat hotplug failed: ptr={wlHot1.window.pointer} kbd={wlHot1.window.keyboard} evs={hotEvs.size}")
  IO.println "lean-ui self-test: Wave 8 OpenType feature/resolvedMap cache, multi-run ellipsis, input windowing, CRLF/nav & seat hotplug"

/-- Wave 9 end-to-end verification (`W9-1`..`W9-4`):
    1. `W9-1`: `.pointerLeave` cancels `activeScrollbarDrag` & `pressedEntity`, and `.scale` / `.resize`
       changes invalidate `lastImeRect` so `zwp_text_input_v3` re-syncs immediately.
    2. `W9-2`: `Wayland.stepWireEvent` decodes `wl_keyboard.enter` held keys (`KEY_LEFTMETA = 125`)
       without spurious presses and resolves subsequent `wl_keyboard.key(released)` to `0xffeb` (`Super_L`).
    3. `W9-3`: `InlineRenameState.renameTextOriginPx` stays at `6px` across `selectAll`, and
       `clickAtShapedRuns` maps proportional HarfBuzz advances onto exact UAX #29 boundaries.
    4. `W9-4`: Single-pass `O(N)` `Vk.coalesceDrawOps` matches `Vk.coalesceDrawOpsQuadraticRef` bit-for-bit
       across a 64-clip mixed scene (with clipped-overflow and `backdropBlur` barriers). -/
def wave9PointerScaleCoalesceSelfTest : IO Unit := do
  -- W9-1: `.pointerLeave` clears phantom scrollbar drag & press; `.scale` clears stale `lastImeRect`.
  let geom := (scrollbarGeometry ⟨0, 0, 6400, 6400⟩ 12800 0).getD default
  let rt0 : Runtime.RuntimeState Int := {
    app := 0
    wayland := { scale120 := 120, pendingW := 800, pendingH := 600 }
    activeScrollbarDrag := some { regionId := 9, grabOffsetSub := 0, lastPy := 0, geom }
    pressedEntity := some 4
    lastImeRect := some ⟨50, 80, 120, 22⟩
  }
  let onEv (s : Int) (ev : Event) : Int × Damage :=
    match ev with | .scrollTo _ off => (Int.ofNat off, none) | _ => (s, none)
  let rtLeave := (rt0.stepEvent onEv .pointerLeave).stepEvent onEv (.pointerMove 120 2560)
  let rtScale := rt0.stepEvent onEv (.scale 192)
  unless rtLeave.activeScrollbarDrag.isNone && rtLeave.pressedEntity.isNone && rtLeave.app == 0 &&
      rtScale.lastImeRect.isNone && rtScale.wayland.scale120 == 192 do
    throw (IO.userError s!"Wave 9 W9-1 pointerLeave/scale hygiene failed: app={rtLeave.app} ime={reprStr rtScale.lastImeRect}")
  -- W9-2: `wl_keyboard.enter` held `KEY_LEFTMETA = 125` -> release `125` -> `.key 0xffeb _ .released`.
  let wl0 : Wayland.WaylandClient := { headless := true }
  let enterEv : Wayland.WlWireEvent := {
    tag := Wayland.tagKeyboard, proxy := 0, opcode := 1,
    args := #[.uint 1, .uint 10, .array (ByteArray.mk #[125, 0, 0, 0])]
  }
  let (wl1, enterOut) ← Wayland.stepWireEvent wl0 enterEv 100
  let relEv : Wayland.WlWireEvent := {
    tag := Wayland.tagKeyboard, proxy := 0, opcode := 3,
    args := #[.uint 2, .uint 120, .uint 125, .uint 0]
  }
  let (wl2, relOut) ← Wayland.stepWireEvent wl1 relEv 120
  let gotSuperRel := relOut.any fun
    | .key 0xffeb _ .released => true
    | _ => false
  unless enterOut.size == 2 && wl1.pressedKeysyms == [(125, 0xffeb)] && wl2.pressedKeysyms.isEmpty && gotSuperRel do
    throw (IO.userError s!"Wave 9 W9-2 wl_keyboard.enter held-keys failed: enter={enterOut.size} syms={reprStr wl1.pressedKeysyms}")
  -- W9-3: `renameTextOriginPx` invariant `6px` + `clickAtShapedRuns` on `"iiiiW\u0301"`, `"a->b"` ligature & multi-run `editorStart`.
  let ir0 := Kit.SidebarTree.InlineRenameState.start "row1" "iiiiW\u0301"
  let mkSG (cid advPx : Nat) : ShapedGlyph := { glyphId := cid + 1, cluster := cid, xAdvance := pxToSub advPx }
  let sRun : InlineRun := { glyphs := [mkSG 0 3, mkSG 1 3, mkSG 2 3, mkSG 3 3, mkSG 4 12, mkSG 5 0] }
  let irClicked := ir0.clickAtShapedRuns 18 [sRun]
  let irEnd := ir0.clickAtShapedRuns 32 [sRun]
  let irLig := Kit.SidebarTree.InlineRenameState.start "row2" "a->b"
  let ligRun : InlineRun := {
    glyphs := [
      mkSG 0 7,
      { glyphId := 50, cluster := 1, xAdvance := pxToSub 14, innerStops := [2] },
      mkSG 3 7
    ]
  }
  let irMidLig := irLig.clickAtShapedRuns 20 [ligRun]
  let irMulti := Kit.SidebarTree.InlineRenameState.start "row3" "ab cd"
  -- Pre-shifted `editorStart := some 3` (matching `Kit.Shaper` / `Widgets.Composer` additive-once convention)
  -- AND unindexed `editorStart := none` multi-run list: both must map `relXPx = 31` onto scalar `4`!
  let multiRunsIndexed : List InlineRun := [
    { editorStart := some 0, scalarLen := some 3, glyphs := [mkSG 0 7, mkSG 1 7, mkSG 2 4] },
    { editorStart := some 3, scalarLen := some 2, glyphs := [mkSG 3 7, mkSG 4 7] }
  ]
  let multiRunsUnindexed : List InlineRun := [
    { scalarLen := some 3, glyphs := [mkSG 0 7, mkSG 1 7, mkSG 2 4] },
    { scalarLen := some 2, glyphs := [mkSG 0 7, mkSG 1 7] }
  ]
  let irMultiIdx := irMulti.clickAtShapedRuns 31 multiRunsIndexed
  let irMultiUnidx := irMulti.clickAtShapedRuns 31 multiRunsUnindexed
  unless Kit.SidebarTree.InlineRenameState.renameTextOriginPx true == 6 &&
      Kit.SidebarTree.InlineRenameState.renameTextOriginPx false == 6 &&
      irClicked.cursor == 4 && irEnd.cursor == 6 && !irClicked.selectAll &&
      irMidLig.cursor == 2 && irMultiIdx.cursor == 4 && irMultiUnidx.cursor == 4 do
    throw (IO.userError s!"Wave 9 W9-3 InlineRename shaped stops failed: c1={irClicked.cursor} c2={irEnd.cursor} lig={irMidLig.cursor} idx={irMultiIdx.cursor} unidx={irMultiUnidx.cursor}")
  -- W9-4: Single-pass `O(N)` `Vk.coalesceDrawOps` matches `Vk.coalesceDrawOpsQuadraticRef` on 64-clip mixed scene.
  let mut insts : Array Vk.GpuPrimRecord := #[]
  let mut ops : Array Vk.RenderOp := #[]
  for i in [0 : 64] do
    let sc : Rect := ⟨Int.ofNat ((i % 16) * 24), Int.ofNat ((i / 16) * 24), 20, 20⟩
    let dst : Rect := if i == 23 then ⟨sc.x - 4, sc.y, 28, 20⟩ else ⟨sc.x + 2, sc.y + 2, 14, 14⟩
    insts := insts.push { dst, uv := ⟨0, 0, 0, 0⟩, clip := sc, radii := (0, 0, 0, 0), colorRGBA := 0xFFFFFFFF, kind := 0 }
    if i == 41 then ops := ops.push (.backdropBlur 8)
    ops := ops.push (.drawBatch i 1 sc)
  let vpClip : Rect := ⟨0, 0, 360, 120⟩
  let fastOps := Vk.coalesceDrawOps insts ops vpClip
  let refOps := Vk.coalesceDrawOpsQuadraticRef insts ops vpClip
  unless fastOps == refOps && fastOps.size < ops.size do
    throw (IO.userError s!"Wave 9 W9-4 coalesceDrawOps parity failed: fast={fastOps.size} ref={refOps.size}")
  IO.println "lean-ui self-test: Wave 9 pointerLeave/scale hygiene, wl_keyboard.enter held-keys, InlineRename shaped stops & O(N) coalesceDrawOps"

def wave10CommandPaletteLruCoalesceSelfTest : IO Unit := do
  -- W10-1: CommandPalette mid-query caret, word jumps, CRLF/tab paste, forward Delete, clickAtPx & UTF-8 applyImeBatch
  let p0 := (({} : Kit.CommandPalette.PaletteState).openFresh).insertText "kyoto notes"
  let (p1, _, _) := p0.onKey #[] 0xff51 2
  let p2 := p1.insertText "dawn "
  let (p3, _, _) := p2.onKey #[] 0xffff 2
  let pPaste := (({} : Kit.CommandPalette.PaletteState).openFresh).insertText "alpha\r\nbeta\tgamma"
  let pClick6 := (({} : Kit.CommandPalette.PaletteState).openFresh.insertText "iiiiiiWWWW").clickAtPx 30
  let pClick7 := (({} : Kit.CommandPalette.PaletteState).openFresh.insertText "iiiiiiWWWW").clickAtPx 32
  let pIme := ({ isOpen := true, query := "café bar", cursor := some 4 } :
    Kit.CommandPalette.PaletteState).applyImeBatch 2 0 "e" "´"
  let pImeSel := ({ isOpen := true, query := "hello", selectedAll := true } :
    Kit.CommandPalette.PaletteState).applyImeBatch 1 0 "x" ""
  let pZalgo := (({} : Kit.CommandPalette.PaletteState).openFresh).insertText
    (String.ofList (List.replicate 250 '\u0301'))
  let pAtCap := ({ isOpen := true, query := String.ofList (List.replicate 240 'a') } :
    Kit.CommandPalette.PaletteState).insertText "\u0301"
  let irIme := ({ rowId := "r", original := "a界z", text := "a界z", cursor := 2, selectAll := false } :
    Kit.SidebarTree.InlineRenameState).applyImeBatch 3 0 "é" ""
  unless p2.query == "kyoto dawn notes" && p3.query == "kyoto dawn " && p3.cursor.isNone &&
      pPaste.query == "alpha beta gamma" && pClick6.effectiveCursor == 6 && pClick7.effectiveCursor == 7 &&
      pIme.query == "cafe bar" && pIme.preedit == "´" && pImeSel.query == "x" &&
      pZalgo.query.toList.length == 240 && pAtCap.query.toList.length == 240 &&
      irIme.text == "aéz" do
    throw (IO.userError s!"Wave 10 W10-1 CommandPalette/IME failed: p2={reprStr p2.query} p3={reprStr p3.query} paste={reprStr pPaste.query} c6={pClick6.effectiveCursor} c7={pClick7.effectiveCursor}")
  -- W10-2: 2-generation zero-allocation `GlyphAtlasCache` resolved-run cache survives cyclic rollover (`cap = 3`)
  let mkKey (idx : Nat) : Text.ResolvedRunKey :=
    { fontId := 11, face := 0x1000, scale := 192, sizeSub := pxToSub 13, text := s!"lbl-{idx}" }
  let mkRun (adv : SubPx) : InlineRun :=
    { scalarLen := some 5, glyphs := [{ glyphId := 65, cluster := 0, xAdvance := adv }] }
  let hiStyle : TextStyle := { color := 0xAABBCCFF, sizeSub := pxToSub 13, lineHeightSub := pxToSub 18 }
  let mut ac : Text.GlyphAtlasCache := {}
  ac := ((ac.insertResolvedRun (mkKey 1) (mkRun 300) 3).insertResolvedRun (mkKey 2) (mkRun 320) 3).insertResolvedRun (mkKey 3) (mkRun 340) 3
  -- Inserting `k4` at `cap = 3` rotates `{k1, k2, k3}` into `resolvedPrevMap` instead of wiping hot keys
  ac := ac.insertResolvedRun (mkKey 4) (mkRun 360) 3
  let some (acHit, rHit) := ac.lookupResolvedRun (mkKey 1) hiStyle 3
    | throw (IO.userError "Wave 10 W10-2 lookupResolvedRun missed hot k1 across rollover")
  ac := acHit
  unless rHit.style.color == 0xAABBCCFF && ac.shapeHits == 1 && ac.resolvedMap.size == 2 &&
      ac.resolvedMap.contains (mkKey 1) && ac.resolvedMap.contains (mkKey 4) &&
      ac.resolvedPrevMap.size == 3 do
    throw (IO.userError s!"Wave 10 W10-2 ResolvedRun 2-gen cache failed: young={ac.resolvedMap.size} old={ac.resolvedPrevMap.size}")
  -- W10-3: Global non-adjacent bidi cluster stop deduplication in `stopsFromShapedRunsBidi`
  let bidiChars := "אבג.md".toList.toArray
  let mkG (cid advPx : Nat) : ShapedGlyph := { glyphId := cid + 10, cluster := cid, xAdvance := pxToSub advPx }
  let bidiRun : InlineRun := { glyphs := [mkG 2 8, mkG 1 8, mkG 0 8, mkG 2 0, mkG 3 4, mkG 4 9, mkG 5 8] }
  let bidiStops := Kit.SidebarTree.InlineRenameState.stopsFromShapedRunsBidi bidiChars 0 0 [bidiRun] none
  unless bidiStops.length == 7 && (bidiStops.map Prod.fst).count 2 == 1 do
    throw (IO.userError s!"Wave 10 W10-3 bidi stop dedup failed: len={bidiStops.length}")
  -- W10-4: Tight-`activeClip` drawBatch coalescer equivalence (`Vk.coalesceDrawOps == Vk.coalesceDrawOpsQuadraticRef`)
  let sc1 : Rect := ⟨10, 10, 40, 20⟩
  let sc2 : Rect := ⟨60, 10, 40, 20⟩
  let sc3 : Rect := ⟨15, 30, 30, 15⟩
  let tightClip : Rect := ⟨0, 0, 90, 50⟩
  let mkInst (r c : Rect) : Vk.GpuPrimRecord :=
    { dst := r, uv := ⟨0, 0, 0, 0⟩, clip := c, radii := (0, 0, 0, 0),
      colorRGBA := 0xFFFFFFFF, kind := 0 }
  let cInsts : Array Vk.GpuPrimRecord := #[
    mkInst ⟨12, 12, 20, 10⟩ sc1,
    mkInst ⟨64, 12, 30, 10⟩ sc2,
    mkInst ⟨20, 32, 20, 10⟩ sc3
  ]
  let cOps : Array Vk.RenderOp := #[
    .drawBatch 0 1 sc1,
    .drawBatch 1 1 sc2,
    .drawBatch 2 1 sc3
  ]
  let cFast := Vk.coalesceDrawOps cInsts cOps tightClip
  let cRef := Vk.coalesceDrawOpsQuadraticRef cInsts cOps tightClip
  unless cFast == cRef && cFast.size == 2 do
    throw (IO.userError s!"Wave 10 W10-4 tight-clip coalesce failed: fast={cFast.size} ref={cRef.size}")
  IO.println "lean-ui self-test: Wave 10 CommandPalette mid-query caret/paste/IME, ResolvedRun 2-gen zero-alloc cache, cluster stop dedup & universal O(N) coalesce"

def wave11WebViewRecoveryWindowStopsSelfTest : IO Unit := do
  -- W11-1 & Orb #2852/#2861: Multi-DPI scale grab release, leave button release, hover replay & WebView crash recovery
  let inp0 : WebView.HybridInputSession := {
    grab := some .webStage, held := [0x110], lastSubX := 500 * 64, lastSubY := 300 * 64,
    webFocused := true, activeScale120 := 192 }
  let (inpSame, relSame) := inp0.onScaleChange 192
  let (inpDpi, relDpi) := inp0.onScaleChange 120
  unless inpSame.grab == some .webStage && !relSame && inpDpi.grab.isNone && inpDpi.held.isEmpty &&
      relDpi && inpDpi.activeScale120 == 120 &&
      inp0.buttonsToReleaseOnLeave == [0x110] &&
      ({ inp0 with grab := some .sidebar } : WebView.HybridInputSession).buttonsToReleaseOnLeave.isEmpty &&
      (inp0.hoverReplayPointDev? 1280 192 true 220 true false).isSome &&
      (inp0.hoverReplayPointDev? 1280 192 true 220 true true).isNone do
    throw (IO.userError "Wave 11 W11-1 HybridInputSession scale/leave/hoverReplay checks failed")
  let (vTop, vBot) := WebView.visibleSelectionRange 0 1573 (some 1463)
  unless WebView.clampSelectionY 1510 vTop vBot < 1463 && WebView.autoscrollDelta 1510 vTop vBot 36 18 > 0 do
    throw (IO.userError "Wave 11 W11-1 dock-clipped selection autoscroll failed")
  let rec0 := (((({ maxRespawns := 2 } : WebView.WebViewRecoveryState).recordResize 1600 1000 192).recordLoadURL
    "https://orb.local/note").recordScrollSubPx 128 4096).recordDraft (some "echo:unsaved-draft")
  let recNav := rec0.recordLoadURL "https://other.example/page"
  let (rec1, inpClean, plan1?) := rec0.onHostDisconnect inp0
  let (_, _, planDup?) := rec1.onHostDisconnect inp0
  let recRetry := rec1.markRespawned false
  let (rec2, _, planRetry?) := recRetry.onHostDisconnect inp0
  let recHealthy := (rec2.markRespawned true).onHealthyFrame
  let (_, _, planOverBudget?) := recHealthy.onHostDisconnect inp0
  let some plan1 := plan1?
    | throw (IO.userError "Wave 11 W11-1 expected recovery plan on first host disconnect")
  unless inpClean.grab.isNone && inpClean.held.isEmpty && !inpClean.webFocused &&
      recNav.draftPayload.isNone && planDup?.isNone && rec1.respawnCount == 1 &&
      planRetry?.isSome && recHealthy.respawnCount == 2 && planOverBudget?.isNone do
    throw (IO.userError "Wave 11 W11-1 duplicate/retry/loop recovery budget or draft clearing failed")
  let hResp ← WebView.respawnFromPlan plan1
  try
    let _ ← WebView.pollMessages hResp
    match (← WebView.acquireFrame hResp) with
    | .rgba8 w ht _ _ =>
      unless w == 1600 && ht == 1000 do
        throw (IO.userError s!"Wave 11 W11-1 respawned frame mismatch: {w}x{ht}")
    | .dmabuf fid w ht _ _ _ =>
      WebView.releaseFrame hResp fid
      unless w == 1600 && ht == 1000 do
        throw (IO.userError s!"Wave 11 W11-1 respawned dmabuf mismatch: {w}x{ht}")
    | .none =>
      throw (IO.userError "Wave 11 W11-1 respawnFromPlan expected initial frame")
  finally
    WebView.destroy hResp
  -- Orb #2843 & #2885: Shared `ImeCaret` interior/hidden preedit & auto-hiding `ComposerScrollbarState`
  let icHid := ImeCaret.fromBytes "にほん" (-1) (-1)
  let icMid := ImeCaret.fromBytes "にほん" 3 3
  let sb0 : Widgets.ComposerScrollbarState := {}
  let sbZero := sb0.onScrollDelta 0 1000
  let sbMoved := (sb0.onScrollDelta 64 1000).onPointerMove 600 590 false
  let sbTouch := sbMoved.onPointerMove 600 590 true
  let sbBlur := sbMoved.onDragStart.onWindowBlur
  unless icHid.hidden && icMid.splitPreedit "にほん" == ("に", "ほん") &&
      !sbZero.isVisible true 1100 && sbMoved.thumbWidthPx == 8 &&
      !sbTouch.gutterExpanded && !sbBlur.dragging do
    throw (IO.userError "Wave 11 ImeCaret or ComposerScrollbarState checks failed")
  -- W11-2 & W11-3: Scrolled pre-shaped `InlineRun` hit-test, RTL terminal x-span & CommandPalette paging
  let mkG (cid advPx : Nat) : ShapedGlyph := { glyphId := cid + 10, cluster := cid, xAdvance := pxToSub advPx }
  let irScroll : Kit.SidebarTree.InlineRenameState := {
    rowId := "r", original := String.ofList (List.replicate 40 'a'),
    text := String.ofList (List.replicate 40 'a'), cursor := 39, selectAll := false }
  let fullRun40 : InlineRun := {
    editorStart := some 0, scalarLen := some 40,
    glyphs := (List.range 40).map fun i => mkG i 7 }
  let irClicked := irScroll.clickAtShapedRuns 22 [fullRun40] 22 (pxToSub 16) (some 39)
  let rtlRun : InlineRun := { glyphs := [mkG 2 8, mkG 1 8, mkG 0 8] }
  let irRtlWin := (Kit.SidebarTree.InlineRenameState.start "r2" "אבג").clickAtShapedRuns 10 [rtlRun] 0 0 (some 2)
  let irRtlFull := (Kit.SidebarTree.InlineRenameState.start "r2" "אבג").clickAtShapedRuns 10 [rtlRun] 0 0 none
  let ligGlyph : ShapedGlyph := { glyphId := 1, cluster := 0, xAdvance := pxToSub 21, innerStops := [1, 2] }
  let ligStops := Kit.SidebarTree.InlineRenameState.stopsFromShapedRunsWindowed
    "ffix".toList.toArray 0 0 [{ glyphs := [ligGlyph, mkG 3 7] }] (some 2)
  let items30 : Array Kit.CommandPalette.PaletteItem :=
    (List.range 30).toArray.map fun i => { id := s!"id:{i}", title := s!"Item {i}" }
  let palMid : Kit.CommandPalette.PaletteState := { isOpen := true, selectedIdx := 15 }
  let (palPgDn, _, _) := palMid.onKey items30 0xff56 0 false 9
  let (palPgUp, _, _) := palMid.onKey items30 0xff55 0 false 9
  let palShapedRun : InlineRun := { glyphs := [mkG 0 3, mkG 1 3, mkG 2 3, mkG 3 3, mkG 4 11] }
  let palClicked := ({ isOpen := true, query := "iiiiW", selectedAll := true } :
    Kit.CommandPalette.PaletteState).clickAtShapedRuns 15 [palShapedRun]
  unless irClicked.cursor == 22 && irRtlWin.cursor == 1 && irRtlFull.cursor == 1 &&
      ligStops == [(0, 0), (1, pxToSub 7), (2, pxToSub 14)] &&
      palPgDn.selectedIdx == 24 && palPgUp.selectedIdx == 6 &&
      palClicked.effectiveCursor == 4 && !palClicked.selectedAll do
    throw (IO.userError s!"Wave 11 W11-2/3 stops or paging failed: scrolled={irClicked.cursor} rtl={irRtlWin.cursor} dn={palPgDn.selectedIdx} up={palPgUp.selectedIdx} cur={palClicked.effectiveCursor}")
  -- Kit ScrollPhysics flick inertia, fast-coast tap-to-brake & OverlayScrollbarState fade/gutter expansion
  let sp0 : Kit.AppShell.ScrollPhysics := { limitPx := 2000 }
  let sp1 := sp0.applyScrollDelta (pxToSub 40) 100 true
  let spLift := sp1.onScrollStop true 108
  let (spCoast1, subMoved) := spLift.stepCoastSub 116
  let (spBraked, tapConsumed) := ({ spCoast1 with velPxPerMs := 1.2, coasting := true }).onPointerButtonDown true
  let (_, relConsumed) := spBraked.onPointerButtonUp true
  let ovBounds : Rect := ⟨pxToSub 220, pxToSub 35, pxToSub 1060, pxToSub 765⟩
  let ov0 := ({} : Kit.AppShell.OverlayScrollbarState).onScrollMoved true 1000
  let ovGutter := ov0.onPointerMoveInBounds ovBounds (pxToSub 1272) (pxToSub 200)
  let ovPrims := Kit.AppShell.overlayScrollbarPrims 120 true ovBounds (pxToSub 3000) (pxToSub 400) ovGutter 1200
  unless spLift.coasting && subMoved && tapConsumed && relConsumed && !spBraked.coasting &&
      ov0.opacity true 1200 == 255 && ov0.opacity true 1820 < 255 && ov0.opacity true 1820 > 0 &&
      ov0.opacity true 2000 == 0 && !ov0.needsAnimationTick true 2000 &&
      ovGutter.thumbWidthPx == 8 && ovPrims.size == 2 do
    throw (IO.userError "Kit ScrollPhysics / OverlayScrollbarState checks failed")
  IO.println "lean-ui self-test: Wave 11 WebView crash recovery/autoscroll, shared ImeCaret, windowed O(N) shaped stops, CommandPalette paging & auto-hide scrollbar"

/-- `ImageTierBank.put` box-downscales a 504×504 1px checkerboard into a 256px cell
(252×252 inner, exact 2×). Each destination pixel averages a 2×2 black/white block to 128.
A nearest-texel blit yields 0 or 255 and fails this check. -/
def sheetBoxDownscaleSelfTest : IO Unit := do
  let w := 504
  let h := 504
  let mut px := ByteArray.emptyWithCapacity (w * h * 4)
  for y in [:h] do
    for x in [:w] do
      let c : UInt8 := if (x + y) % 2 == 0 then 0 else 255
      px := px.push c |>.push c |>.push c |>.push 255
  let img : RasterImage := { width := w, height := h, rgba := px, generation := 1 }
  let (bank, _) :=
    (Kit.Media.ImageTierBank.create 8 (packSheet := true) (cellSizePx := 256)).put "checker" img
  let some entry := bank.peekEntry? "checker"
    | throw (IO.userError "sheet box downscale: put did not retain the checkerboard")
  unless entry.sheetRect.w == 252 && entry.sheetRect.h == 252 do
    throw (IO.userError s!"sheet box downscale: expected 252×252 inner, got {entry.sheetRect.w}×{entry.sheetRect.h}")
  let sx := entry.sheetRect.x.toNat
  let sy := entry.sheetRect.y.toNat
  let i := (sy * bank.sheetWidth + sx) * 4
  let r := (bank.sheetRgba.get! i).toNat
  let g := (bank.sheetRgba.get! (i + 1)).toNat
  let b := (bank.sheetRgba.get! (i + 2)).toNat
  let a := (bank.sheetRgba.get! (i + 3)).toNat
  let near128 (v : Nat) : Bool := v ≥ 127 && v ≤ 129
  unless near128 r && near128 g && near128 b && a == 255 do
    throw (IO.userError s!"sheet box downscale: cell pixel rgba=({r},{g},{b},{a}), expected 128±1 and alpha 255")
  IO.println "lean-ui self-test: ImageTierBank.put 2× box downscale of a checkerboard is 128"

/-- Wave R2: monotonic shell clock, palette-first overlay mask, unpaired-release swallow,
Escape priority with preedit safety, divider grab/release, ghost-thumb removal, and a
quiescent shell that requests no frame. -/
def shellControllerSelfTest : IO Unit := do
  let s0 : Kit.ShellController.ShellControllerState := { lastClockMs := 500 }
  let (s1, now1) := s0.stepClock 420
  let (s2, now2) := s1.stepClock 640
  let modal : Kit.ShellController.ShellControllerState := { modalOpen := true }
  let (modalDown, modalTgt) := modal.routePointerDown false true
  let (modalUp, modalUpTgt) := modalDown.routePointerUp
  let menu : Kit.ShellController.ShellControllerState :=
    { contextMenuOpen := true, paletteOpen := true, modalOpen := true }
  -- Palette is topmost: Escape clears it before the context menu, then the modal.
  let (palEsc, palTgt) := menu.routeKey true true false
  let (menuEsc, menuTgt) := palEsc.routeKey true true false
  let (modEsc, modTgt) := menuEsc.routeKey true true false
  let trapped := (menu.routeKey true false false).2
  let (preeditSt, preeditTgt) := menu.routeKey true true true
  let (releaseSt, releaseTgt) := menu.routeKey false true false
  let wheelStacked := menu.routeWheel
  let menuOnly : Kit.ShellController.ShellControllerState := { contextMenuOpen := true }
  let wheelMenu := menuOnly.routeWheel
  let (dismissed, dismissTgt) := menuOnly.routePointerDown false true
  let (afterRelease, unpairedTgt) := dismissed.routePointerUp
  let (grab, grabTgt) := ({} : Kit.ShellController.ShellControllerState).routePointerDown false true
  let moveTgt := grab.routePointerMove
  let (released, upTgt) := grab.routePointerUp
  let opened := ({ activeDividerDrag := true } : Kit.ShellController.ShellControllerState).openPalette
  let sp : Kit.AppShell.ScrollPhysics := { coasting := false }
  let sb : Kit.AppShell.OverlayScrollbarState := {}
  let idle := Kit.ShellController.needsFrameFromShell sp sb 0 false false false false false false
  let sbFaded : Kit.AppShell.OverlayScrollbarState := { lastScrollMs := some 0, pointerNearRight := false }
  let removal := Kit.ShellController.needsFrameFromShell sp sbFaded 930 false true false false false false
  let settled := Kit.ShellController.needsFrameFromShell sp sbFaded 930 false false false false false false
  unless now1 == 500 && s1.lastClockMs == 500 && now2 == 640 && s2.lastClockMs == 640 &&
      modalTgt == .swallowed && modalDown.modalOpen && !modalDown.activeDividerDrag &&
      modalDown.swallowNextPointerUp &&
      modalUpTgt == .swallowed && !modalUp.swallowNextPointerUp && modalUp.modalOpen &&
      palTgt == .swallowed && !palEsc.paletteOpen && palEsc.contextMenuOpen && palEsc.modalOpen &&
      menuTgt == .swallowed && !menuEsc.contextMenuOpen && menuEsc.modalOpen && !menuEsc.paletteOpen &&
      modTgt == .swallowed && !modEsc.modalOpen &&
      trapped == .overlay &&
      preeditTgt == .overlay && preeditSt.paletteOpen && preeditSt.contextMenuOpen && preeditSt.modalOpen &&
      releaseTgt == .overlay && releaseSt == menu &&
      wheelStacked == .overlay &&
      wheelMenu == .swallowed &&
      dismissTgt == .swallowed && dismissed.swallowNextPointerUp && !dismissed.contextMenuOpen &&
      unpairedTgt == .swallowed && !afterRelease.swallowNextPointerUp &&
      grabTgt == .divider && grab.activeDividerDrag &&
      moveTgt == .divider &&
      upTgt == .divider && !released.activeDividerDrag &&
      opened.paletteOpen && !opened.activeDividerDrag &&
      idle == false &&
      removal == true &&
      settled == false &&
      Kit.ShellController.needsAnimationTick false false false false == false &&
      Kit.ShellController.needsFrame false false false == false &&
      Kit.ShellController.needsFrame false false true == true do
    throw (IO.userError "Wave R2 ShellController monotonic clock, overlay mask, Escape priority, divider grab, or zero-idle check failed")
  IO.println "lean-ui self-test: Wave R2 ShellController monotonic clock, palette-first focus trap, unpaired release, preedit Escape, ghost-thumb removal, and zero-idle frame"

end LeanUI.SelfTest

def main : IO UInt32 := do
  try
    -- Plane fds of one DMA-BUF are the same file; another buffer is not.
    let a ← LeanUI.FFI.memfdFromBytes (ByteArray.mk #[1, 2, 3, 4])
    let b ← LeanUI.FFI.memfdFromBytes (ByteArray.mk #[1, 2, 3, 4])
    let a2 ← LeanUI.FFI.fdDup a
    let same ← LeanUI.FFI.fdSameFile a a2
    let other ← LeanUI.FFI.fdSameFile a b
    for fd in [a, b, a2] do LeanUI.FFI.fdClose fd
    unless same && !other do throw (IO.userError s!"fdSameFile: dup {same}, other buffer {other}")
    LeanUI.SelfTest.frameStatsSelfTest
    LeanUI.editorInputSelfTest
    LeanUI.SelfTest.mixedScrollSelfTest
    LeanUI.SelfTest.pointerGesturesSelfTest
    LeanUI.SelfTest.hoverDamageSelfTest
    LeanUI.SelfTest.runtimeLifecycleSelfTest
    LeanUI.SelfTest.wordMotionAndSelectionSelfTest
    LeanUI.SelfTest.wave6ReliabilityAndShadowSelfTest
    LeanUI.SelfTest.wave7KitComposerCacheSelfTest
    LeanUI.SelfTest.wave8ShaperPasteNavSelfTest
    LeanUI.SelfTest.wave9PointerScaleCoalesceSelfTest
    LeanUI.SelfTest.wave10CommandPaletteLruCoalesceSelfTest
    LeanUI.SelfTest.wave11WebViewRecoveryWindowStopsSelfTest
    LeanUI.SelfTest.indexedLruSelfTest
    LeanUI.jsonSelfTest
    LeanUI.WebView.selfTest
    LeanUI.SelfTest.imageTextureSelfTest
    LeanUI.SelfTest.sheetBoxDownscaleSelfTest
    LeanUI.SelfTest.shellControllerSelfTest
    IO.println "lean-ui self-test: ok"
    return 0
  catch e =>
    IO.eprintln s!"lean-ui self-test: {e}"
    return 1
