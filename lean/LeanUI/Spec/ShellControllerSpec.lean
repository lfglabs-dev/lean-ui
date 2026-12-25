import LeanUI.Kit.ShellController
/-!
# ShellControllerSpec — Overlay Focus Trap, Monotonic Clock & Zero-Idle Frames

## Human Spec Card
- **Pinned target**: `lfglabs-dev/lean-ui` @ `ed93f21` (Wave R1 on `main`), branch
  `feat/wave-r2-shell-controller`.
  Covered files: `lean/LeanUI/Kit/ShellController.lean`, `lean/LeanUI/Kit.lean`,
  `lean/LeanUI/SelfTest.lean`.
- **Intent & violation harm**: Shell events under a modal, palette or context menu never hit
  content or the sidebar divider, Escape peels those layers in that priority order, the shell
  clock never moves backwards, and a quiescent shell (no coast, no scrollbar fade, no spinner,
  no transition, no input, no async data) requests zero idle frames. A leak activates a row
  under a modal; a clock rollback replays a stale gesture; an always-redraw mutant burns a
  frame on every poll.
- **Requirement mapping**:
  - `R1 (monotonic clock)` → `stepClock_monotonic`, `stepClock_frame`
  - `R2 (overlay pointer never hits content or divider)` → `routePointerDown_overlay_never_hits_content`
  - `R3 (wheel under any overlay never hits content)` → `routeWheel_overlay_never_hits_content`
  - `R4 (keys under an overlay never hit content)` → `routeKey_overlay_focus_trap`
  - `R5 (Escape dismisses context menu, then palette, then modal)` → `routeKey_escape_dismisses_priority`
  - `R6 (divider grab captures move and release clears it)` → `routePointerMove_divider_grab`,
    `routePointerUp_releases_divider_grab`
  - `R7 (zero idle frames)` → `quiescent_zero_idle_frames`
- **Reachable positive trace**: `shellController_reachable_positive_trace` — clock `500` then raw
  `420` stays at `500`; a modal outside-press on the divider is `.swallowed` and does not start
  a grab; Escape on `{contextMenu, palette, modal}` clears only the context menu.
- **Epistemic boundary**:
  - **Proved (`kernel-checked`)**: every theorem in this module (`0 sorry`, `0 native_decide`).
  - **Counterexample / mutant-refuted**: `mutantStepClockRollback` (writes `rawNowMs`, fails at
    `lastClockMs = 500`, `raw = 420`); `mutantRouteWheelLeaksContextMenu` (wheel → `.content`
    while a context menu is open); `mutantRouteKeyLeaksPalette` (key → `.content` while the
    palette is open); `mutantAlwaysRedrawFrame` (`true` on a quiescent poll).
  - **Unchecked (caller obligations & TCB)**: Wayland delivery in `c/lean_ui_wayland.c` and the
    runtime that must actually call these pure routers. `scrollbarFadeActive` passes
    `hasOverflow := true` because `OverlayScrollbarState` has no overflow field; a caller that
    already knows `hasOverflow = false` must not treat a stale `lastScrollMs` as a fade.
  - **Outside scope**: pixel hit-testing (`nearDivider`, overlay geometry), theme token values,
    and whether the platform scheduler honors `needsFrame = false`.
-/
namespace LeanUI.Spec.ShellControllerSpec

open LeanUI.Kit.ShellController
open ShellControllerState

/-! ## 1. Monotonic clock -/

theorem stepClock_monotonic (s : ShellControllerState) (raw : Nat) :
    (s.stepClock raw).2 ≥ s.lastClockMs ∧
      (s.stepClock raw).2 ≥ raw ∧
      (s.stepClock raw).1.lastClockMs = (s.stepClock raw).2 := by
  unfold ShellControllerState.stepClock
  dsimp only
  refine ⟨Nat.le_max_left _ _, Nat.le_max_right _ _, rfl⟩

/-- `stepClock` writes the clock and leaves every routing flag alone. -/
theorem stepClock_frame (s : ShellControllerState) (raw : Nat) :
    let s' := (s.stepClock raw).1
    s'.darkTheme = s.darkTheme ∧ s'.modalOpen = s.modalOpen ∧
      s'.paletteOpen = s.paletteOpen ∧ s'.contextMenuOpen = s.contextMenuOpen ∧
      s'.activeDividerDrag = s.activeDividerDrag := by
  simp [ShellControllerState.stepClock]

/-! ## 2. Overlay focus trap -/

theorem routePointerDown_overlay_never_hits_content (s : ShellControllerState)
    (inside onDiv : Bool) (h : s.hasOverlay = true) :
    (s.routePointerDown inside onDiv).2 ≠ .content ∧
      (s.routePointerDown inside onDiv).2 ≠ .divider := by
  rcases s with ⟨_, _, modal, pal, menu, _⟩
  simp only [ShellControllerState.hasOverlay, ShellControllerState.routePointerDown] at h ⊢
  cases inside <;>
    cases modal <;>
      cases pal <;>
        cases menu <;>
          cases onDiv <;>
            simp_all

theorem routeWheel_overlay_never_hits_content (s : ShellControllerState) (h : s.hasOverlay = true) :
    s.routeWheel ≠ .content := by
  rcases s with ⟨_, _, modal, pal, menu, _⟩
  simp only [ShellControllerState.hasOverlay, ShellControllerState.routeWheel] at h ⊢
  cases modal <;>
    cases pal <;>
      cases menu <;>
        simp_all

theorem routeKey_overlay_focus_trap (s : ShellControllerState) (isEsc : Bool)
    (h : s.hasOverlay = true) :
    (s.routeKey isEsc).2 ≠ .content := by
  rcases s with ⟨_, _, modal, pal, menu, _⟩
  simp only [ShellControllerState.hasOverlay, ShellControllerState.routeKey] at h ⊢
  cases modal <;>
    cases pal <;>
      cases menu <;>
        cases isEsc <;>
          simp_all

/-- Escape peels one layer: context menu before palette before modal. Other fields stay. -/
theorem routeKey_escape_dismisses_priority (s : ShellControllerState) :
    (s.contextMenuOpen = true →
      (s.routeKey true).2 = .swallowed ∧
        (s.routeKey true).1.contextMenuOpen = false ∧
        (s.routeKey true).1.paletteOpen = s.paletteOpen ∧
        (s.routeKey true).1.modalOpen = s.modalOpen ∧
        (s.routeKey true).1.darkTheme = s.darkTheme ∧
        (s.routeKey true).1.lastClockMs = s.lastClockMs ∧
        (s.routeKey true).1.activeDividerDrag = s.activeDividerDrag) ∧
    (s.contextMenuOpen = false ∧ s.paletteOpen = true →
      (s.routeKey true).2 = .swallowed ∧
        (s.routeKey true).1.paletteOpen = false ∧
        (s.routeKey true).1.contextMenuOpen = false ∧
        (s.routeKey true).1.modalOpen = s.modalOpen ∧
        (s.routeKey true).1.darkTheme = s.darkTheme ∧
        (s.routeKey true).1.lastClockMs = s.lastClockMs) ∧
    (s.contextMenuOpen = false ∧ s.paletteOpen = false ∧ s.modalOpen = true →
      (s.routeKey true).2 = .swallowed ∧
        (s.routeKey true).1.modalOpen = false ∧
        (s.routeKey true).1.contextMenuOpen = false ∧
        (s.routeKey true).1.paletteOpen = false) := by
  rcases s with ⟨_, _, modal, pal, menu, _⟩
  cases modal <;>
    cases pal <;>
      cases menu <;>
        simp [ShellControllerState.routeKey, ShellControllerState.hasOverlay]

theorem routePointerMove_divider_grab (s : ShellControllerState) (h : s.activeDividerDrag = true) :
    s.routePointerMove = .divider := by
  simp [ShellControllerState.routePointerMove, h]

theorem routePointerUp_releases_divider_grab (s : ShellControllerState) :
    (s.routePointerUp).1.activeDividerDrag = false := by
  rcases s with ⟨_, _, modal, pal, menu, drag⟩
  cases drag <;>
    cases modal <;>
      cases pal <;>
        cases menu <;>
          simp [ShellControllerState.routePointerUp, ShellControllerState.hasOverlay]

/-! ## 3. Zero-idle frames -/

theorem quiescent_zero_idle_frames :
    needsAnimationTick false false false false = false ∧
      needsFrame false false false = false ∧
      ∀ c f sp tr : Bool,
        needsAnimationTick c f sp tr = true ↔ (c = true ∨ f = true ∨ sp = true ∨ tr = true) := by
  refine ⟨rfl, rfl, ?_⟩
  intro c f sp tr
  cases c <;>
    cases f <;>
      cases sp <;>
        cases tr <;>
          simp [needsAnimationTick]

/-- Clock hold, modal swallow on the divider, and one-layer Escape, on one concrete state. -/
theorem shellController_reachable_positive_trace :
    let s : ShellControllerState := { lastClockMs := 500 }
    let (held, now) := s.stepClock 420
    let modal : ShellControllerState := { modalOpen := true, activeDividerDrag := false }
    let (afterPress, press) := modal.routePointerDown false true
    let stacked : ShellControllerState :=
      { contextMenuOpen := true, paletteOpen := true, modalOpen := true }
    let (afterEsc, esc) := stacked.routeKey true
    now = 500 ∧ held.lastClockMs = 500 ∧
      press = .swallowed ∧ afterPress.modalOpen = true ∧ afterPress.activeDividerDrag = false ∧
      esc = .swallowed ∧ afterEsc.contextMenuOpen = false ∧
      afterEsc.paletteOpen = true ∧ afterEsc.modalOpen = true ∧
      needsFrame false false false = false := by
  unfold ShellControllerState.stepClock ShellControllerState.routePointerDown
    ShellControllerState.hasOverlay ShellControllerState.routeKey needsFrame
  decide

/-! ## 4. Two-sided mutant witnesses -/

/-- Writes `rawNowMs` straight into the clock, so a late packet rewinds time. -/
def mutantStepClockRollback (s : ShellControllerState) (rawNowMs : Nat) :
    ShellControllerState × Nat :=
  ({ s with lastClockMs := rawNowMs }, rawNowMs)

theorem mutant_stepClock_rollback_breaks_monotonicity :
    let s : ShellControllerState := { lastClockMs := 500 }
    let raw : Nat := 420
    (mutantStepClockRollback s raw).1.lastClockMs = 420 ∧
      (mutantStepClockRollback s raw).2 < s.lastClockMs ∧
      (s.stepClock raw).2 = 500 ∧
      (s.stepClock raw).1.lastClockMs = 500 := by
  unfold mutantStepClockRollback ShellControllerState.stepClock
  decide

/-- A context menu lets the wheel through to the rows underneath. -/
def mutantRouteWheelLeaksContextMenu (s : ShellControllerState) : ShellRouteTarget :=
  if s.contextMenuOpen then .content
  else s.routeWheel

theorem mutant_routeWheel_leaks_context_menu :
    let s : ShellControllerState := { contextMenuOpen := true }
    mutantRouteWheelLeaksContextMenu s = .content ∧
      s.routeWheel = .swallowed ∧
      mutantRouteWheelLeaksContextMenu s ≠ s.routeWheel := by
  unfold mutantRouteWheelLeaksContextMenu ShellControllerState.routeWheel
  decide

/-- A key while the palette is open falls through to content. -/
def mutantRouteKeyLeaksPalette (s : ShellControllerState) (isEscape : Bool) :
    ShellControllerState × ShellRouteTarget :=
  if s.paletteOpen then (s, .content)
  else s.routeKey isEscape

theorem mutant_routeKey_leaks_palette :
    let s : ShellControllerState := { paletteOpen := true }
    (mutantRouteKeyLeaksPalette s false).2 = .content ∧
      (s.routeKey false).2 = .overlay ∧
      (mutantRouteKeyLeaksPalette s false).2 ≠ (s.routeKey false).2 := by
  unfold mutantRouteKeyLeaksPalette ShellControllerState.routeKey ShellControllerState.hasOverlay
  decide

/-- Quiescent polls still draw: `needsFrame … || true`. -/
def mutantAlwaysRedrawFrame (needsTick hasInputEvent hasAsyncData : Bool) : Bool :=
  needsFrame needsTick hasInputEvent hasAsyncData || true

theorem mutant_always_redraw_violates_zero_idle :
    mutantAlwaysRedrawFrame false false false = true ∧
      needsFrame false false false = false ∧
      mutantAlwaysRedrawFrame false false false ≠ needsFrame false false false := by
  unfold mutantAlwaysRedrawFrame needsFrame
  decide

end LeanUI.Spec.ShellControllerSpec
