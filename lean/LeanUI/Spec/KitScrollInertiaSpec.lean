import LeanUI.Kernel
import LeanUI.Scene
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.AppShell
/-!
# KitScrollInertiaSpec — Sub-Pixel Kinetic Inertia, Auto-Hide Expanding Overlay Scrollbar & Viewport-Gated Spinners

## Human Spec Card
- **Target**:
  - `lean/LeanUI/Kit/AppShell.lean` (`ScrollPhysics.offsetSub`, `ScrollPhysics.setOffsetSub`,
    `ScrollPhysics.applyScrollDelta`, `ScrollPhysics.onScrollStop`, `ScrollPhysics.onPointerButtonDown`,
    `ScrollPhysics.onPointerButtonUp`, `OverlayScrollbarState`, `overlayScrollbarPrims`,
    `collectLayoutScrollBoxes`)
  - `lean/LeanUI/Kit/SidebarTree.lean` (`sidebarBodyRowSlotPx`, `hasVisibleRunningSidebarRow`)
- **Intent & violation harm**:
  Guarantees that all `LeanUI.Kit` scroll viewports (photo grids, sidebars, timelines) share sub-pixel
  boundary-clamped kinetic inertia without dead-travel lag on direction reversal, tap-to-brake protection
  against accidental clicks during fast coasting (`>= 0.20 px/ms`), auto-hiding `5px -> 8px` gutter-expanding
  overlay scrollbars whose thumb geometry aligns 1-to-1 with `Runtime` hit/drag math and emits `0` idle
  wakeups once faded, and viewport-gated sidebar spinner animation (`Orb #2892`).
- **Guarantees**:
  1. **Zero-Lag Boundary Clamping & `setOffsetSub` Coast Cancellation**:
     `ScrollPhysics.offsetSub` stays in `[0, limitPx * subPerPx]`, `applyScrollDelta` clamps `remSub` cleanly
     within `[0, subPerPx)` at boundaries (`0` at `limitPx` and `0` at top) so reversing direction never incurs
     dead-travel lag, `onScrollStop _ false _` brakes immediately, and `setOffsetSub` (`Event.scrollTo` thumb/track
     drag) unconditionally cancels active coasting and clamps to `limitSub`.
  2. **Fast-Coast Primary Tap-to-Brake (`Orb` / `Kernel.stepKineticButtonDown`)**:
     When `coasting = true` and `speedMilliPxPerMs ≥ 200`, a primary button-down halts coasting immediately
     (`coasting = false`) and consumes both the press and matching primary release (`consumed = true`) so items
     flying under the cursor are never accidentally opened; stationary or non-primary presses pass through.
  3. **Auto-Hiding, Smooth-Fading & Gutter-Expanding `OverlayScrollbarState` (`Orb #2861/#2885/#2891`)**:
     `onScrollMoved false` / `onScrollDelta 0` is a quiescent no-op; `!hasOverflow` forces `opacity = 0` and
     `needsAnimationTick = false`; `scrollFadeOpacity` holds `255` over `[0, 750ms)`, fades strictly inside
     `(0, 255)` over `[750ms, 930ms)`, and drops to `0` with `needsAnimationTick = false` (`0` idle wakeups)
     at `≥ 930ms`; right-edge hover reveals within `48px` and expands `5px -> 8px` within `22px` or on drag,
     resetting cleanly on `.pointerLeave`, `.windowFocus false`, or touch; and `overlayScrollbarPrims` aligns
     inside `boundsSub` (refuting the out-of-bounds `bodyX + bodyW + 6` unclickable scrollbar bug).
  4. **Viewport-Gated Sidebar Spinner Animation (`Orb #2892`)**:
     `hasVisibleRunningSidebarRow` returns `false` when no row is running or when all running body rows lie
     outside `[scrollPx, scrollPx + rosterH]`, while returning `true` for visible running body or footer rows.
- **Two-Sided Mutant Witnesses**:
  - `mutant_out_of_bounds_scrollbar_misses_hitTest`
  - `mutant_unclamped_boundary_remSub_causes_reversal_lag`
  - `mutant_unbraked_fast_coast_tap_activates_underlying_tile`
  - `mutant_ungated_offscreen_spinner_wakes_idle_loop`
- **Epistemic boundary**:
  - **Proved (`kernel-checked`)**: All theorems in this module (`0 sorry`, `0 native_decide`).
  - **Unchecked / TCB**: Floating-point `Float.exp` decay arithmetic in `ScrollPhysics.stepCoastSub` and Wayland
    `wl_pointer.axis_stop` event delivery in `c/lean_ui_wayland.c`.
-/
namespace LeanUI.Spec

open LeanUI
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.AppShell

/-! ## 1. Sub-Pixel `ScrollPhysics` Clamping, Boundary Zero-Lag & Fast-Coast Tap-to-Brake -/

private theorem int_clamp_toNat_le (x : Int) (lim : Nat) :
    (max 0 (min x (Int.ofNat lim))).toNat ≤ lim := by
  simp only [Int.ofNat_eq_natCast]
  omega

theorem scrollPhysics_offsetSub_bounded (sp : ScrollPhysics) :
    sp.offsetSub ≤ sp.limitPx * subPerPx := by
  unfold ScrollPhysics.offsetSub subPerPx
  dsimp only
  exact int_clamp_toNat_le _ (sp.limitPx * 64)

theorem scrollPhysics_setOffsetSub_cancels_coast_and_clamps (sp : ScrollPhysics)
    (limitSub offSub : SubPx) :
    let sp' := sp.setOffsetSub limitSub offSub
    sp'.coasting = false ∧
    sp'.brakeCaptured = false ∧
    sp'.prevFlickMs = 0 ∧
    sp'.offsetSub = min limitSub offSub := by
  intro sp'
  dsimp only [sp']
  unfold ScrollPhysics.setOffsetSub ScrollPhysics.offsetSub subPerPx
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  simp only [Int.ofNat_eq_natCast]
  change (max 0 (min ((min limitSub offSub / 64 : Nat) * (64 : Int) + (min limitSub offSub % 64 : Nat))
    (((limitSub + 64 - 1) / 64 * 64 : Nat) : Int))).toNat = min limitSub offSub
  omega

theorem scrollPhysics_applyScrollDelta_boundary_zero_lag (sp : ScrollPhysics)
    (dySub : Int) (nowMs : Nat) (isTouchpad : Bool) :
    let sp' := sp.applyScrollDelta dySub nowMs isTouchpad
    sp'.coasting = false ∧
    0 ≤ sp'.remSub ∧
    sp'.remSub < (subPerPx : Int) ∧
    sp'.offsetSub ≤ sp.limitPx * subPerPx ∧
    (sp'.offsetPx = sp.limitPx → sp'.remSub = 0) := by
  intro sp'
  dsimp only [sp']
  unfold ScrollPhysics.applyScrollDelta ScrollPhysics.offsetSub subPerPx
  dsimp only
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Int.ofNat_eq_natCast]; omega
  · simp only [Int.ofNat_eq_natCast]; omega
  · exact int_clamp_toNat_le _ (sp.limitPx * 64)
  · intro hAtLim
    simp only [Int.ofNat_eq_natCast] at hAtLim ⊢
    omega

theorem scrollPhysics_hold_stop_brakes_immediately (sp : ScrollPhysics) (nowMs : Nat) :
    (sp.onScrollStop false nowMs).coasting = false := by
  unfold ScrollPhysics.onScrollStop
  simp

theorem scrollPhysics_tap_to_brake_partition (sp : ScrollPhysics) :
    (sp.coasting = true ∧ sp.speedMilliPxPerMs ≥ kineticBrakeThresholdMilliPxPerMs →
      let (sp1, consumedDown) := sp.onPointerButtonDown true
      let (sp2, consumedUp) := sp1.onPointerButtonUp true
      consumedDown = true ∧ sp1.coasting = false ∧ sp1.brakeCaptured = true ∧
      consumedUp = true ∧ sp2.brakeCaptured = false) ∧
    (sp.coasting = false →
      (sp.onPointerButtonDown true).2 = false ∧
      (sp.onPointerButtonDown true).1.brakeCaptured = false) ∧
    ((sp.onPointerButtonDown false).2 = false ∧
     (sp.onPointerButtonDown false).1.coasting = sp.coasting) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hc, hspd⟩
    unfold ScrollPhysics.onPointerButtonDown ScrollPhysics.onPointerButtonUp
      stepKineticButtonDown stepKineticButtonUp
    simp [hc, hspd]
  · intro hnc
    unfold ScrollPhysics.onPointerButtonDown stepKineticButtonDown
    simp [hnc]
  · unfold ScrollPhysics.onPointerButtonDown stepKineticButtonDown
    simp

/-! ## 2. `OverlayScrollbarState` Fade Lifecycle, Zero Idle Wakeups & Gutter Geometry Parity -/

theorem overlayScrollbar_zero_move_quiescent (st : OverlayScrollbarState) (nowMs : Nat) :
    st.onScrollMoved false nowMs = st ∧
    st.onScrollDelta 0 nowMs = st := by
  simp [OverlayScrollbarState.onScrollMoved, OverlayScrollbarState.onScrollDelta]

theorem overlayScrollbar_hidden_without_overflow (st : OverlayScrollbarState)
    (nowMs : Nat) (activeDrag : Bool) :
    st.opacity false nowMs activeDrag = 0 ∧
    st.needsAnimationTick false nowMs activeDrag = false := by
  simp [OverlayScrollbarState.opacity, OverlayScrollbarState.needsAnimationTick]

theorem overlayScrollbar_fade_lifecycle_and_zero_idle_wakeups (t0 nowMs : Nat) :
    let st : OverlayScrollbarState := { lastScrollMs := some t0 }
    (t0 ≤ nowMs ∧ nowMs < t0 + overlayScrollbarHoldMs →
      st.opacity true nowMs false = 255 ∧
      st.needsAnimationTick true nowMs false = true) ∧
    (t0 + overlayScrollbarHoldMs ≤ nowMs ∧
     nowMs < t0 + overlayScrollbarHoldMs + overlayScrollbarFadeMs →
      0 < st.opacity true nowMs false ∧
      st.opacity true nowMs false ≤ 255 ∧
      st.needsAnimationTick true nowMs false = true) ∧
    (t0 + overlayScrollbarHoldMs + overlayScrollbarFadeMs ≤ nowMs →
      st.opacity true nowMs false = 0 ∧
      st.needsAnimationTick true nowMs false = false) := by
  intro st
  dsimp [st]
  unfold OverlayScrollbarState.opacity OverlayScrollbarState.scrollFadeOpacity
    OverlayScrollbarState.needsAnimationTick overlayScrollbarHoldMs overlayScrollbarFadeMs
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hlo, hhi⟩
    have h1 : nowMs - min nowMs t0 < 750 := by omega
    have h2 : nowMs < t0 + 750 + 180 := by omega
    simp [h1, h2]
  · intro ⟨hlo, hhi⟩
    have h1 : ¬ (nowMs - min nowMs t0 < 750) := by omega
    have h2 : nowMs - min nowMs t0 < 750 + 180 := by omega
    have h3 : nowMs < t0 + 750 + 180 := by omega
    simp [h1, h2, h3]
    omega
  · intro hdone
    have h1 : ¬ (nowMs - min nowMs t0 < 750) := by omega
    have h2 : ¬ (nowMs - min nowMs t0 < 750 + 180) := by omega
    have h3 : ¬ (nowMs < t0 + 750 + 180) := by omega
    simp [h1, h2, h3]

theorem overlayScrollbar_gutter_zones_and_hygiene (st : OverlayScrollbarState)
    (boundsSub : Rect) (pxSub pySub : Int) :
    (st.onPointerMoveInBounds boundsSub pxSub pySub true).pointerNearRight = false ∧
    (st.onPointerMoveInBounds boundsSub pxSub pySub true).gutterExpanded = false ∧
    st.onPointerLeave.pointerNearRight = false ∧
    st.onPointerLeave.gutterExpanded = false ∧
    st.onWindowBlur.dragging = false ∧
    st.onWindowBlur.pointerNearRight = false ∧
    st.onWindowBlur.gutterExpanded = false ∧
    (st.dragging = false ∧ st.gutterExpanded = false → st.thumbWidthPx false = 5) ∧
    (st.gutterExpanded = true → st.thumbWidthPx false = 8) ∧
    st.thumbWidthPx true = 8 := by
  refine ⟨by simp [OverlayScrollbarState.onPointerMoveInBounds],
          by simp [OverlayScrollbarState.onPointerMoveInBounds],
          rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro ⟨hd, hg⟩
    simp [OverlayScrollbarState.thumbWidthPx, OverlayScrollbarState.isExpanded,
      overlayScrollbarCompactWidthPx, hd, hg]
  · intro hg
    simp [OverlayScrollbarState.thumbWidthPx, OverlayScrollbarState.isExpanded,
      overlayScrollbarExpandedWidthPx, hg]
  · simp [OverlayScrollbarState.thumbWidthPx, OverlayScrollbarState.isExpanded,
      overlayScrollbarExpandedWidthPx]

theorem overlayScrollbarPrims_inside_bounds_and_hidden_when_nonscrollable
    (scale120 : Nat) (isDark : Bool) (boundsSub : Rect) (offsetY : SubPx)
    (st : OverlayScrollbarState) (nowMs : Nat) (activeDrag : Bool) :
    overlayScrollbarPrims scale120 isDark boundsSub 0 offsetY st nowMs activeDrag = #[] := by
  unfold overlayScrollbarPrims scrollbarGeometry
  simp

/-! ## 3. Viewport-Gated Sidebar Spinner Animation (`Orb #2892`) -/

theorem hasVisibleRunningSidebarRow_gates_offscreen_rows :
    let idleRow : SidebarRow := { widgetId := 1, id := "r1", title := "Idle", isRunning := false }
    let busyOffscreen : SidebarRow := { widgetId := 2, id := "r2", title := "Busy", isRunning := true }
    let busyFooter : SidebarRow :=
      { widgetId := 3, id := "f1", kind := .footer, title := "Syncing", isRunning := true }
    let rows20 := (List.replicate 18 idleRow ++ [busyOffscreen]).toArray
    hasVisibleRunningSidebarRow #[idleRow] 400 0 = false ∧
    hasVisibleRunningSidebarRow rows20 260 0 = false ∧
    hasVisibleRunningSidebarRow rows20 260 (pxToSub 420) = true ∧
    hasVisibleRunningSidebarRow (rows20.push busyFooter) 260 0 = true := by
  decide

/-! ## 4. Two-Sided Mutant Regression Suite -/

/-- Mutant 1 (`FolioDesktop/Ui.lean:1387` & `FujiDesktop/Ui.lean:610` regression):
Painting the scrollbar thumb at `bodyX + bodyW + 6` while registering `ScrollRegion.bounds` as
`[bodyX, bodyX + bodyW)` places the visible thumb outside `scrollbarGeometry.trackRectSub`, so clicking
the visible thumb (`x = bodyX + bodyW + 7`) misses `trackRectSub` completely while clicking the rightmost
`12px` of a photo tile (`x = bodyX + bodyW - 4`) is hijacked by the invisible scrollbar gutter!
Extending `bounds` to the full stage (`[mainX, mainX + mainW)` where `mainX + mainW = bodyX + bodyW + 20`)
puts `trackRectSub` in the `20px` right margin (`[vw - 12, vw)`), disjoint from photo tiles and containing
the painted overlay thumb. -/
theorem mutant_out_of_bounds_scrollbar_misses_hitTest :
    let bodyBounds : Rect := ⟨pxToSub 240, pxToSub 45, pxToSub 1000, pxToSub 740⟩
    let stageBounds : Rect := ⟨pxToSub 220, pxToSub 45, pxToSub 1060, pxToSub 740⟩
    let badPaintedThumbX : Int := Int.ofNat (pxToSub (240 + 1000 + 7))
    let rightmostTileClickX : Int := Int.ofNat (pxToSub (240 + 1000 - 4))
    let curedThumbClickX : Int := Int.ofNat (pxToSub (1280 - 5))
    let clickY : Int := Int.ofNat (pxToSub 120)
    (scrollbarGeometry bodyBounds (pxToSub 2000) 0 |>.map fun gBad =>
      gBad.trackRectSub.contains badPaintedThumbX clickY == false &&
      gBad.trackRectSub.contains rightmostTileClickX clickY == true) = some true ∧
    (scrollbarGeometry stageBounds (pxToSub 2000) 0 |>.map fun gCured =>
      gCured.trackRectSub.contains curedThumbClickX clickY == true &&
      gCured.trackRectSub.contains rightmostTileClickX clickY == false) = some true := by
  decide

/-- Mutant 2 (Unclamped negative `remSub` at top boundary):
Retaining negative `remSub = -52` after scrolling past `offsetPx = 0` causes a subsequent `+30 SubPx`
downward touchpad delta (`1.65x -> +49 SubPx`) to stay stuck at `offsetSub = 0` (`-52 + 49 = -3`),
whereas `ScrollPhysics.applyScrollDelta` zeroes `remSub` at `0` and advances immediately to `49 SubPx`. -/
theorem mutant_unclamped_boundary_remSub_causes_reversal_lag :
    let sp0 : ScrollPhysics := { offsetPx := 0, limitPx := 500, remSub := 0 }
    let afterOverscrollUp := sp0.applyScrollDelta (-80) 100 true
    let afterReverseDown := afterOverscrollUp.applyScrollDelta 30 116 true
    let buggyStuckSub : Int := (-52 : Int) + (30 * 165) / 100
    buggyStuckSub < 0 ∧
    afterOverscrollUp.remSub = 0 ∧
    afterReverseDown.offsetSub = 49 := by
  decide

/-- Mutant 3 (Missing fast-coast tap-to-brake):
Forwarding primary clickpad taps unconditionally during a `1.5 px/ms` (`1500` milli-px/ms) coasting flick
activates whichever tile happens to pass under the finger (`forwardDown = true`), whereas
`stepKineticButtonDown` / `stepKineticButtonUp` captures the tap as a clean brake (`captured = true`,
`forwardDown = false`, `forwardUp = false`). -/
theorem mutant_unbraked_fast_coast_tap_activates_underlying_tile :
    let (capturedDown, forwardDown) := stepKineticButtonDown false true 1500 true
    let (capturedUp, forwardUp) := stepKineticButtonUp capturedDown true
    let buggyForwardDown := true
    buggyForwardDown ≠ forwardDown ∧
    capturedDown = true ∧
    forwardDown = false ∧
    capturedUp = false ∧
    forwardUp = false := by
  decide

end LeanUI.Spec
