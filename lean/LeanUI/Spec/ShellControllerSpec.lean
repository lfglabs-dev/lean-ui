import LeanUI.Kit.ShellController
/-!
# ShellControllerSpec — Overlay Focus Trap, Monotonic Clock & Zero-Idle Frames

## Human Spec Card
- **Pinned target**: `lfglabs-dev/lean-ui` @ `fc9c3eb` (branch `feat/wave-r2-shell-controller`).
  Covered files: `lean/LeanUI/Kit/ShellController.lean`, `lean/LeanUI/SelfTest.lean`,
  this module.
- **Intent & violation harm**: Shell events under a modal, palette or context menu never hit
  content or the sidebar divider. Painter's order matches `composeAppShellSceneWithScroll`:
  palette, then context menu, then modal. An outside press swallows the following pointer-up.
  Escape on a key-down with no IME preedit peels exactly one layer in that order; a key-up or
  an Escape while a preedit is active does not. The shell clock never moves backwards. A
  quiescent shell (no coast, no scrollbar fade, no ghost-thumb removal, no spinner, no
  transition, no input, no async data) requests zero idle frames. A leak activates a row under
  a modal; a clock rollback replays a stale gesture; an always-redraw or dropped-async mutant
  burns a frame or skips a payload; a release that peels again closes a second layer.
- **Requirement mapping**:
  - `R1 (monotonic clock)` → `stepClock_exact`, `stepClock_frame`
  - `R2 (overlay pointer never hits content or divider)` → `overlay_blocks_content`,
    `no_overlay_routes_exact`
  - `R3 (wheel Z-order; context menu never hits content)` → `routeWheel_z_order`,
    `overlay_blocks_content`
  - `R4 (keys under an overlay never hit content; preedit and release stay on the overlay)` →
    `overlay_blocks_content`, `routeKey_escape_priority_and_preedit`
  - `R5 (Escape peels palette, then context menu, then modal; release does not double-peel)` →
    `routeKey_escape_priority_and_preedit`
  - `R6 (divider grab captures move, release clears it, outside press swallows the unpaired up)` →
    `routePointerMove_divider_grab`, `routePointerUp_releases_divider_grab`,
    `unpaired_release_swallows`
  - `R7 (zero idle frames, including fade termination and one ghost-thumb removal frame)` →
    `needsFrame_exact`, `needsFrameFromShell_fade_terminates_and_ghost_removal`
  - `wellFormed` (grab excludes overlay) → `open_and_blur_establish_wellFormed`,
    `wellFormed_preserved`
- **Reachable positive trace**: `shellController_reachable_positive_trace` — clock `500` then raw
  `420` stays at `500`; a modal outside-press on the divider is `.swallowed`, sets
  `swallowNextPointerUp`, and the following release is `.swallowed`; Escape on
  `{palette, contextMenu, modal}` clears only the palette; Escape with a preedit leaves every
  flag unchanged and returns `.overlay`; an outside press on a context menu swallows the
  matching release; at `nowMs = 930` a previously visible thumb requests one removal frame and
  the next poll with `prevThumbVisible = false` requests none.
- **Epistemic boundary**:
  - **Proved (`kernel-checked`)**: every theorem in this module (`0 sorry`, `0 native_decide`).
  - **Counterexample / mutant-refuted**:
    - R1 `mutantStepClockRollback` (writes `rawNowMs`; fails at `lastClockMs = 500`, `raw = 420`)
    - R2 `mutantRoutePointerDownLeaks` (outside modal press → `.content`)
    - R3 `mutantRouteWheelLeaksContextMenu` (wheel → `.content` while a context menu is open)
    - R4 `mutantRouteKeyLeaksPalette` (key → `.content` while the palette is open)
    - R5 `mutantEscapeWrongZOrder` (key-down closes the context menu before the palette;
      key-up peels both the palette and the context menu)
    - R6 `mutantPointerUpKeepsGrab` (release leaves `activeDividerDrag = true`)
    - R7 `mutantAlwaysRedrawFrame` (`true` on a quiescent poll) and
      `mutantNeedsFrameDropsAsync` (`hasAsyncData` ignored)
  - **Unchecked (caller obligations & TCB)**: Wayland delivery in `c/lean_ui_wayland.c` and the
    runtime that must call these pure routers. `scrollbarFadeActive` passes `hasOverflow := true`
    because `OverlayScrollbarState` has no overflow field; a caller that already knows
    `hasOverflow = false` must not treat a stale `lastScrollMs` as a fade. `hasPreedit` is
    supplied by the caller from `CommandPalette` / IME state; this router does not read the
    palette string. `prevThumbVisible` is the previous frame's thumb visibility.
  - **Outside scope**: pixel hit-testing (`nearDivider`, overlay geometry), theme token values,
    `CommandPalette.onKey` itself, and whether the platform scheduler honors `needsFrame = false`.
-/
namespace LeanUI.Spec.ShellControllerSpec

open LeanUI.Kit.ShellController
open ShellControllerState

/-! ## 1. Monotonic clock -/

theorem stepClock_exact (s : ShellControllerState) (raw : Nat) :
    (s.stepClock raw).2 = max s.lastClockMs raw ∧
      (s.stepClock raw).1.lastClockMs = max s.lastClockMs raw ∧
      (s.stepClock raw).2 ≥ s.lastClockMs ∧
      (s.stepClock raw).2 ≥ raw := by
  unfold ShellControllerState.stepClock
  dsimp only
  refine ⟨rfl, rfl, Nat.le_max_left _ _, Nat.le_max_right _ _⟩

/-- `stepClock` writes the clock and leaves every routing flag alone. -/
theorem stepClock_frame (s : ShellControllerState) (raw : Nat) :
    let s' := (s.stepClock raw).1
    s'.darkTheme = s.darkTheme ∧ s'.modalOpen = s.modalOpen ∧
      s'.paletteOpen = s.paletteOpen ∧ s'.contextMenuOpen = s.contextMenuOpen ∧
      s'.activeDividerDrag = s.activeDividerDrag ∧
      s'.swallowNextPointerUp = s.swallowNextPointerUp := by
  simp [ShellControllerState.stepClock]

/-! ## 2. `wellFormed`: a grab and an overlay never coexist -/

theorem open_and_blur_establish_wellFormed (s : ShellControllerState) :
    wellFormed s.openPalette ∧ wellFormed s.openContextMenu ∧
      wellFormed s.openModal ∧ wellFormed s.onBlurOrLeave ∧
      (s.openPalette).paletteOpen = true ∧
      (s.openPalette).activeDividerDrag = false ∧
      (s.openPalette).swallowNextPointerUp = false ∧
      (s.openPalette).contextMenuOpen = s.contextMenuOpen ∧
      (s.openPalette).modalOpen = s.modalOpen ∧
      (s.openContextMenu).contextMenuOpen = true ∧
      (s.openContextMenu).activeDividerDrag = false ∧
      (s.openModal).modalOpen = true ∧
      (s.openModal).activeDividerDrag = false ∧
      (s.onBlurOrLeave).activeDividerDrag = false ∧
      (s.onBlurOrLeave).swallowNextPointerUp = false ∧
      (s.onBlurOrLeave).paletteOpen = s.paletteOpen ∧
      (s.onBlurOrLeave).contextMenuOpen = s.contextMenuOpen ∧
      (s.onBlurOrLeave).modalOpen = s.modalOpen := by
  simp [wellFormed, ShellControllerState.openPalette, ShellControllerState.openContextMenu,
    ShellControllerState.openModal, ShellControllerState.onBlurOrLeave, ShellControllerState.hasOverlay]

theorem wellFormed_preserved (s : ShellControllerState)
    (inside onDiv pressed isEscape hasPreedit : Bool) (raw : Nat) (hw : wellFormed s) :
    wellFormed (s.routePointerDown inside onDiv).1 ∧
      wellFormed (s.routePointerUp).1 ∧
      wellFormed (s.routeKey pressed isEscape hasPreedit).1 ∧
      wellFormed (s.stepClock raw).1 ∧
      wellFormed s.toggleTheme := by
  rcases s with ⟨clock, dark, modal, pal, menu, drag, swallow⟩
  simp only [wellFormed, ShellControllerState.hasOverlay, ShellControllerState.routePointerDown,
    ShellControllerState.routePointerUp, ShellControllerState.routeKey, ShellControllerState.stepClock,
    ShellControllerState.toggleTheme] at hw ⊢
  cases modal
    <;> cases pal
    <;> cases menu
    <;> cases drag
    <;> cases swallow
    <;> cases inside
    <;> cases onDiv
    <;> cases pressed
    <;> cases isEscape
    <;> cases hasPreedit
    <;> simp_all

/-! ## 3. Overlay focus trap -/

theorem not_drag_of_overlay (s : ShellControllerState) (hw : wellFormed s) (ho : s.hasOverlay = true) :
    s.activeDividerDrag = false := by
  cases hd : s.activeDividerDrag with
  | false => rfl
  | true => nomatch (hw hd).symm.trans ho

/-- Under `wellFormed`, an open overlay takes pointer move, and no router returns `.content` or
a divider hit. -/
theorem overlay_blocks_content (s : ShellControllerState)
    (inside onDiv pressed isEscape hasPreedit : Bool)
    (hw : wellFormed s) (ho : s.hasOverlay = true) :
    s.routePointerMove = .overlay ∧
      (s.routePointerUp).2 ≠ .content ∧ (s.routePointerUp).2 ≠ .divider ∧
      (s.routePointerDown inside onDiv).2 ≠ .content ∧
      (s.routePointerDown inside onDiv).2 ≠ .divider ∧
      s.routeWheel ≠ .content ∧
      (s.routeKey pressed isEscape hasPreedit).2 ≠ .content := by
  have hd : s.activeDividerDrag = false := not_drag_of_overlay s hw ho
  rcases s with ⟨_, _, modal, pal, menu, drag, swallow⟩
  subst hd
  simp only [wellFormed, ShellControllerState.hasOverlay, ShellControllerState.routePointerMove,
    ShellControllerState.routePointerUp, ShellControllerState.routePointerDown,
    ShellControllerState.routeWheel, ShellControllerState.routeKey] at hw ho ⊢
  cases modal
    <;> cases pal
    <;> cases menu
    <;> cases swallow
    <;> cases inside
    <;> cases onDiv
    <;> cases pressed
    <;> cases isEscape
    <;> cases hasPreedit
    <;> simp_all

theorem routeWheel_z_order (s : ShellControllerState) :
    (s.paletteOpen = true → s.routeWheel = .overlay) ∧
      (s.paletteOpen = false → s.contextMenuOpen = true → s.routeWheel = .swallowed) ∧
      (s.paletteOpen = false → s.contextMenuOpen = false → s.modalOpen = true →
        s.routeWheel = .overlay) ∧
      (s.hasOverlay = false → s.routeWheel = .content) := by
  rcases s with ⟨_, _, modal, pal, menu, _, _⟩
  cases modal
    <;> cases pal
    <;> cases menu
    <;> simp [ShellControllerState.routeWheel, ShellControllerState.hasOverlay]

/-- No overlay, no grab, no pending swallow: the routers are exactly content, except a divider
press which starts a grab. -/
theorem no_overlay_routes_exact (s : ShellControllerState)
    (ho : s.hasOverlay = false) (hd : s.activeDividerDrag = false)
    (hs : s.swallowNextPointerUp = false)
    (pressed isEscape hasPreedit : Bool) :
    s.routePointerDown false false = (s, .content) ∧
      s.routePointerDown false true = ({ s with activeDividerDrag := true }, .divider) ∧
      s.routeWheel = .content ∧
      s.routeKey pressed isEscape hasPreedit = (s, .content) := by
  rcases s with ⟨clock, dark, modal, pal, menu, drag, swallow⟩
  simp only [ShellControllerState.hasOverlay, ShellControllerState.routePointerDown,
    ShellControllerState.routeWheel, ShellControllerState.routeKey] at ho ⊢
  cases modal
    <;> cases pal
    <;> cases menu
    <;> cases drag
    <;> cases swallow
    <;> cases pressed
    <;> cases isEscape
    <;> cases hasPreedit
    <;> simp_all

/-- Outside press on a context menu (palette closed) arms `swallowNextPointerUp`. The following
release is `.swallowed`, never `.content`. -/
theorem unpaired_release_swallows (s : ShellControllerState)
    (hMenu : s.contextMenuOpen = true) (hPal : s.paletteOpen = false) (onDiv : Bool) :
    let (s1, tgt) := s.routePointerDown false onDiv
    tgt = .swallowed ∧
      s1.swallowNextPointerUp = true ∧
      s1.contextMenuOpen = false ∧
      s1.paletteOpen = false ∧
      s1.activeDividerDrag = false ∧
      s1.modalOpen = s.modalOpen ∧
      (s1.routePointerUp).2 = .swallowed ∧
      (s1.routePointerUp).2 ≠ .content ∧
      (s1.routePointerUp).1.swallowNextPointerUp = false ∧
      (s1.routePointerUp).1.activeDividerDrag = false := by
  rcases s with ⟨clock, dark, modal, pal, menu, drag, swallow⟩
  cases modal
    <;> cases pal
    <;> cases menu
    <;> cases drag
    <;> cases swallow
    <;> cases onDiv
    <;> simp_all [ShellControllerState.routePointerDown, ShellControllerState.routePointerUp,
      ShellControllerState.hasOverlay]

/-- Escape on a press with no preedit peels one layer: palette, then context menu, then modal.
Every other field stays. A key-up, or Escape while a preedit is active, returns `.overlay` and
changes nothing. -/
theorem routeKey_escape_priority_and_preedit (s : ShellControllerState)
    (pressed isEscape hasPreedit : Bool) :
    (s.paletteOpen = true → pressed = true → isEscape = true → hasPreedit = false →
      s.routeKey pressed isEscape hasPreedit = ({ s with paletteOpen := false }, .swallowed)) ∧
    (s.paletteOpen = false → s.contextMenuOpen = true →
      pressed = true → isEscape = true → hasPreedit = false →
      s.routeKey pressed isEscape hasPreedit = ({ s with contextMenuOpen := false }, .swallowed)) ∧
    (s.paletteOpen = false → s.contextMenuOpen = false → s.modalOpen = true →
      pressed = true → isEscape = true → hasPreedit = false →
      s.routeKey pressed isEscape hasPreedit = ({ s with modalOpen := false }, .swallowed)) ∧
    (s.hasOverlay = true → pressed = false ∨ hasPreedit = true →
      s.routeKey pressed isEscape hasPreedit = (s, .overlay)) := by
  rcases s with ⟨clock, dark, modal, pal, menu, drag, swallow⟩
  simp only [ShellControllerState.hasOverlay, ShellControllerState.routeKey]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp hpr he hpre
    subst hp hpr he hpre
    simp
  · intro hp hm hpr he hpre
    subst hp hm hpr he hpre
    cases modal <;> simp
  · intro hp hm hmod hpr he hpre
    subst hp hm hmod hpr he hpre
    simp
  · intro ho hrel
    cases pressed
      <;> cases hasPreedit
      <;> cases isEscape
      <;> cases modal
      <;> cases pal
      <;> cases menu
      <;> simp_all

theorem routePointerMove_divider_grab (s : ShellControllerState) (h : s.activeDividerDrag = true) :
    s.routePointerMove = .divider := by
  simp [ShellControllerState.routePointerMove, h]

theorem routePointerUp_releases_divider_grab (s : ShellControllerState) :
    (s.routePointerUp).1.activeDividerDrag = false := by
  rcases s with ⟨_, _, modal, pal, menu, drag, swallow⟩
  cases modal
    <;> cases pal
    <;> cases menu
    <;> cases drag
    <;> cases swallow
    <;> simp [ShellControllerState.routePointerUp, ShellControllerState.hasOverlay]

/-! ## 4. Zero-idle frames -/

theorem needsFrame_exact (tick hasInput hasAsync : Bool) :
    needsFrame tick hasInput hasAsync = true ↔
      (tick = true ∨ hasInput = true ∨ hasAsync = true) := by
  cases tick
    <;> cases hasInput
    <;> cases hasAsync
    <;> simp [needsFrame]

/-- Past `holdMs + fadeMs` (`930`) the fade clock is off. If the thumb was still painted, exactly
one removal frame is owed; once `prevThumbVisible` is false the shell stays idle. -/
theorem needsFrameFromShell_fade_terminates_and_ghost_removal (t0 nowMs : Nat)
    (hnow : nowMs ≥ t0 + 930) :
    let sp : LeanUI.Kit.AppShell.ScrollPhysics := { coasting := false }
    let sb : LeanUI.Kit.AppShell.OverlayScrollbarState :=
      { lastScrollMs := some t0, pointerNearRight := false }
    needsFrameFromShell sp sb nowMs false false false false false false = false ∧
      needsFrameFromShell sp sb nowMs false true false false false false = true := by
  intro sp sb
  have h1 : ¬ (nowMs - min nowMs t0 < 750) := by omega
  have h2 : ¬ (nowMs - min nowMs t0 < 750 + 180) := by omega
  have h3 : ¬ (nowMs < t0 + 750 + 180) := by omega
  unfold needsFrameFromShell scrollbarFadeActive needsFrame needsAnimationTick
    LeanUI.Kit.AppShell.OverlayScrollbarState.needsAnimationTick
    LeanUI.Kit.AppShell.OverlayScrollbarState.opacity
    LeanUI.Kit.AppShell.OverlayScrollbarState.scrollFadeOpacity
    LeanUI.Kit.AppShell.overlayScrollbarHoldMs
    LeanUI.Kit.AppShell.overlayScrollbarFadeMs
  dsimp [sp, sb]
  simp [h1, h2, h3]

/-- Clock hold, modal swallow of the matching release, palette-first Escape, preedit safety,
unpaired context-menu release, and the ghost-thumb frame, on concrete states. -/
theorem shellController_reachable_positive_trace :
    let s : ShellControllerState := { lastClockMs := 500 }
    let (held, now) := s.stepClock 420
    let modal : ShellControllerState := { modalOpen := true, activeDividerDrag := false }
    let (afterPress, press) := modal.routePointerDown false true
    let (afterUp, up) := afterPress.routePointerUp
    let stacked : ShellControllerState :=
      { contextMenuOpen := true, paletteOpen := true, modalOpen := true }
    let (afterEsc, esc) := stacked.routeKey true true false
    let (preeditSt, preeditTgt) := stacked.routeKey true true true
    let menuOnly : ShellControllerState := { contextMenuOpen := true }
    let (dismissed, dismissTgt) := menuOnly.routePointerDown false true
    let (_, releaseTgt) := dismissed.routePointerUp
    let sp : LeanUI.Kit.AppShell.ScrollPhysics := { coasting := false }
    let sb : LeanUI.Kit.AppShell.OverlayScrollbarState :=
      { lastScrollMs := some 0, pointerNearRight := false }
    now = 500 ∧ held.lastClockMs = 500 ∧
      press = .swallowed ∧ afterPress.modalOpen = true ∧ afterPress.activeDividerDrag = false ∧
      afterPress.swallowNextPointerUp = true ∧
      up = .swallowed ∧ afterUp.swallowNextPointerUp = false ∧
      esc = .swallowed ∧ afterEsc.paletteOpen = false ∧
      afterEsc.contextMenuOpen = true ∧ afterEsc.modalOpen = true ∧
      preeditTgt = .overlay ∧ preeditSt.paletteOpen = true ∧
      preeditSt.contextMenuOpen = true ∧ preeditSt.modalOpen = true ∧
      dismissTgt = .swallowed ∧ dismissed.swallowNextPointerUp = true ∧
      dismissed.contextMenuOpen = false ∧
      releaseTgt = .swallowed ∧
      needsFrameFromShell sp sb 930 false true false false false false = true ∧
      needsFrameFromShell sp sb 930 false false false false false false = false ∧
      needsFrame false false false = false := by
  unfold ShellControllerState.stepClock ShellControllerState.routePointerDown
    ShellControllerState.hasOverlay ShellControllerState.routePointerUp
    ShellControllerState.routeKey needsFrame needsFrameFromShell scrollbarFadeActive
    needsAnimationTick
    LeanUI.Kit.AppShell.OverlayScrollbarState.needsAnimationTick
    LeanUI.Kit.AppShell.OverlayScrollbarState.opacity
    LeanUI.Kit.AppShell.OverlayScrollbarState.scrollFadeOpacity
    LeanUI.Kit.AppShell.overlayScrollbarHoldMs
    LeanUI.Kit.AppShell.overlayScrollbarFadeMs
  decide

/-! ## 5. Two-sided mutant witnesses -/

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

/-- An outside press while a modal is open falls through to the divider underneath. -/
def mutantRoutePointerDownLeaks (s : ShellControllerState) (inside onDiv : Bool) :
    ShellControllerState × ShellRouteTarget :=
  if s.hasOverlay then (s, .content) else s.routePointerDown inside onDiv

theorem mutant_routePointerDown_leaks_overlay :
    let s : ShellControllerState := { modalOpen := true }
    (mutantRoutePointerDownLeaks s false true).2 = .content ∧
      (s.routePointerDown false true).2 = .swallowed ∧
      (s.routePointerDown false true).1.activeDividerDrag = false ∧
      (mutantRoutePointerDownLeaks s false true).2 ≠ (s.routePointerDown false true).2 := by
  unfold mutantRoutePointerDownLeaks ShellControllerState.routePointerDown
    ShellControllerState.hasOverlay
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
def mutantRouteKeyLeaksPalette (s : ShellControllerState) (pressed isEscape hasPreedit : Bool) :
    ShellControllerState × ShellRouteTarget :=
  if s.paletteOpen then (s, .content) else s.routeKey pressed isEscape hasPreedit

theorem mutant_routeKey_leaks_palette :
    let s : ShellControllerState := { paletteOpen := true }
    (mutantRouteKeyLeaksPalette s true false false).2 = .content ∧
      (s.routeKey true false false).2 = .overlay ∧
      (mutantRouteKeyLeaksPalette s true false false).2 ≠ (s.routeKey true false false).2 := by
  unfold mutantRouteKeyLeaksPalette ShellControllerState.routeKey ShellControllerState.hasOverlay
  decide

/-- Escape uses the old Z-order on key-down, and a key-up peels a second layer when both the
palette and a context menu are open. `pressed`, `isEscape` and `hasPreedit` all change the result. -/
def mutantEscapeWrongZOrder (s : ShellControllerState) (pressed isEscape hasPreedit : Bool) :
    ShellControllerState × ShellRouteTarget :=
  if !s.hasOverlay then
    (s, .content)
  else if !isEscape || hasPreedit then
    (s, .overlay)
  else if pressed then
    if s.contextMenuOpen then
      ({ s with contextMenuOpen := false }, .swallowed)
    else if s.paletteOpen then
      ({ s with paletteOpen := false }, .swallowed)
    else
      ({ s with modalOpen := false }, .swallowed)
  else if s.contextMenuOpen && s.paletteOpen then
    ({ s with contextMenuOpen := false, paletteOpen := false }, .swallowed)
  else if s.contextMenuOpen then
    ({ s with contextMenuOpen := false }, .swallowed)
  else if s.paletteOpen then
    ({ s with paletteOpen := false }, .swallowed)
  else
    ({ s with modalOpen := false }, .swallowed)

theorem mutant_escape_wrong_z_order :
    let s : ShellControllerState :=
      { paletteOpen := true, contextMenuOpen := true, modalOpen := true }
    let real := s.routeKey true true false
    let bad := mutantEscapeWrongZOrder s true true false
    real.2 = .swallowed ∧ real.1.paletteOpen = false ∧ real.1.contextMenuOpen = true ∧
      real.1.modalOpen = true ∧
      bad.2 = .swallowed ∧ bad.1.contextMenuOpen = false ∧ bad.1.paletteOpen = true ∧
      bad.1 ≠ real.1 := by
  unfold mutantEscapeWrongZOrder ShellControllerState.routeKey ShellControllerState.hasOverlay
  decide

theorem mutant_escape_release_double_peel :
    let s : ShellControllerState := { paletteOpen := true, contextMenuOpen := true }
    let real := s.routeKey false true false
    let bad := mutantEscapeWrongZOrder s false true false
    real.2 = .overlay ∧ real.1.paletteOpen = true ∧ real.1.contextMenuOpen = true ∧
      bad.2 = .swallowed ∧ bad.1.contextMenuOpen = false ∧ bad.1.paletteOpen = false ∧
      bad ≠ real := by
  unfold mutantEscapeWrongZOrder ShellControllerState.routeKey ShellControllerState.hasOverlay
  decide

/-- Pointer-up reports the divider but leaves the grab held, so the next move is still captured. -/
def mutantPointerUpKeepsGrab (s : ShellControllerState) : ShellControllerState × ShellRouteTarget :=
  if s.activeDividerDrag then (s, .divider) else s.routePointerUp

theorem mutant_pointer_up_keeps_grab :
    let s : ShellControllerState := { activeDividerDrag := true }
    (mutantPointerUpKeepsGrab s).1.activeDividerDrag = true ∧
      (mutantPointerUpKeepsGrab s).2 = .divider ∧
      (s.routePointerUp).1.activeDividerDrag = false ∧
      (s.routePointerUp).2 = .divider ∧
      (mutantPointerUpKeepsGrab s).1 ≠ (s.routePointerUp).1 := by
  unfold mutantPointerUpKeepsGrab ShellControllerState.routePointerUp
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

/-- Async data is dropped, so a payload that arrives on an idle shell never paints. -/
def mutantNeedsFrameDropsAsync (tick input async : Bool) : Bool :=
  -- `async && !async` is identically false, so a payload never requests a frame.
  tick || input || (async && !async)

theorem mutant_drops_async_data :
    mutantNeedsFrameDropsAsync false false true = false ∧
      needsFrame false false true = true ∧
      mutantNeedsFrameDropsAsync false false true ≠ needsFrame false false true := by
  unfold mutantNeedsFrameDropsAsync needsFrame
  decide

end LeanUI.Spec.ShellControllerSpec
