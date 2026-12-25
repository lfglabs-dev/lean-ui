import LeanUI.Kit.AppShell
/-!
# LeanUI.Kit.ShellController — Overlay Hit-Mask, Monotonic Clock & Zero-Idle Frames

Pure router for the desktop shell. Pointer, wheel and key events are classified before they
reach content, and a frame is requested only for coasting, a scrollbar fade, a spinner, a
transition, a fresh input event, or async data. A quiescent shell asks for nothing.
-/
namespace LeanUI.Kit.ShellController

/-- Where a shell event is delivered. `.swallowed` is consumed and must not reach content. -/
inductive ShellRouteTarget where
  | overlay
  | divider
  | content
  | swallowed
  deriving Repr, BEq, DecidableEq

/-- Routing flags plus the last accepted millisecond timestamp. -/
structure ShellControllerState where
  lastClockMs : Nat := 0
  darkTheme : Bool := true
  modalOpen : Bool := false
  paletteOpen : Bool := false
  contextMenuOpen : Bool := false
  activeDividerDrag : Bool := false
  deriving Repr, DecidableEq

namespace ShellControllerState

/-- A modal, the command palette, or a context menu is covering the shell. -/
@[inline] def hasOverlay (s : ShellControllerState) : Bool :=
  s.modalOpen || s.paletteOpen || s.contextMenuOpen

/-- Advance the shell clock. `rawNowMs` may go backwards; the stored clock never does. -/
def stepClock (s : ShellControllerState) (rawNowMs : Nat) : ShellControllerState × Nat :=
  let nowMs := max s.lastClockMs rawNowMs
  ({ s with lastClockMs := nowMs }, nowMs)

@[inline] def toggleTheme (s : ShellControllerState) : ShellControllerState :=
  { s with darkTheme := !s.darkTheme }

/-- Primary pointer press. An open overlay never leaks to `.content` or `.divider`.
Outside a context menu or palette the press is swallowed and that layer closes.
A modal is focus-trapped: the press is swallowed and the modal stays open.
With no overlay, a divider hit starts a grab; everything else is content. -/
def routePointerDown (s : ShellControllerState) (insideOverlay : Bool) (onDivider : Bool) :
    ShellControllerState × ShellRouteTarget :=
  if s.hasOverlay then
    if insideOverlay then
      (s, .overlay)
    else if s.contextMenuOpen then
      ({ s with contextMenuOpen := false }, .swallowed)
    else if s.paletteOpen then
      ({ s with paletteOpen := false }, .swallowed)
    else
      (s, .swallowed)
  else if onDivider then
    ({ s with activeDividerDrag := true }, .divider)
  else
    (s, .content)

/-- Pointer motion. An active divider grab wins over an overlay. -/
def routePointerMove (s : ShellControllerState) : ShellRouteTarget :=
  if s.activeDividerDrag then .divider
  else if s.hasOverlay then .overlay
  else .content

/-- Pointer release. A divider grab always ends; the flag is clear afterwards. -/
def routePointerUp (s : ShellControllerState) : ShellControllerState × ShellRouteTarget :=
  if s.activeDividerDrag then
    ({ s with activeDividerDrag := false }, .divider)
  else if s.hasOverlay then
    (s, .overlay)
  else
    (s, .content)

/-- Wheel. A context menu swallows it. A palette or modal keeps it on the overlay.
Otherwise it scrolls content. -/
def routeWheel (s : ShellControllerState) : ShellRouteTarget :=
  if s.contextMenuOpen then .swallowed
  else if s.paletteOpen || s.modalOpen then .overlay
  else .content

/-- Key. Escape dismisses the top overlay only: context menu, then palette, then modal.
Any other key while an overlay is open stays on that overlay and never reaches content. -/
def routeKey (s : ShellControllerState) (isEscape : Bool) : ShellControllerState × ShellRouteTarget :=
  if s.hasOverlay then
    if isEscape then
      if s.contextMenuOpen then
        ({ s with contextMenuOpen := false }, .swallowed)
      else if s.paletteOpen then
        ({ s with paletteOpen := false }, .swallowed)
      else
        ({ s with modalOpen := false }, .swallowed)
    else
      (s, .overlay)
  else
    (s, .content)

end ShellControllerState

/-! ## Zero-idle quiescence -/

/-- A frame-tick is owed only while some animation is still moving. -/
@[inline] def needsAnimationTick (coasting : Bool) (scrollbarFadeActive : Bool)
    (spinnerActive : Bool) (transitionActive : Bool) : Bool :=
  coasting || scrollbarFadeActive || spinnerActive || transitionActive

/-- A frame is owed for an animation tick, a new input event, or async data. Nothing else. -/
@[inline] def needsFrame (needsTick : Bool) (hasInputEvent : Bool) (hasAsyncData : Bool) : Bool :=
  needsTick || hasInputEvent || hasAsyncData

/-- The scrollbar fade clock is running. `OverlayScrollbarState` stores `lastScrollMs`,
`pointerNearRight`, `gutterExpanded` and `dragging` — not an overflow bit — so this calls
`OverlayScrollbarState.needsAnimationTick` with overflow assumed. That predicate is already
`false` when `lastScrollMs` is `none`, while a drag or right-edge hover pins the thumb
(`0` fade wakeups), and once `holdMs + fadeMs` has elapsed. No field is invented here. -/
@[inline] def scrollbarFadeActive (sb : AppShell.OverlayScrollbarState) (nowMs : Nat) : Bool :=
  sb.needsAnimationTick true nowMs false

/-- Shell-level idle check: coasting, the real scrollbar fade clock, a spinner, or a transition,
or else a fresh input / async payload. -/
def needsFrameFromShell (sp : AppShell.ScrollPhysics) (sb : AppShell.OverlayScrollbarState)
    (nowMs : Nat) (spinnerActive transitionActive hasInputEvent hasAsyncData : Bool) : Bool :=
  needsFrame (needsAnimationTick sp.coasting (scrollbarFadeActive sb nowMs) spinnerActive transitionActive)
    hasInputEvent hasAsyncData

end LeanUI.Kit.ShellController
