import LeanUI.Kit.AppShell
/-!
# LeanUI.Kit.ShellController — Overlay Hit-Mask, Monotonic Clock & Zero-Idle Frames

Pure router for the desktop shell. Pointer, wheel and key events are classified before they
reach content, and a frame is requested only for coasting, a scrollbar fade (including the one
frame that removes a ghost thumb), a spinner, a transition, a fresh input event, or async data.
A quiescent shell asks for nothing.

Painter's order matches `composeAppShellSceneWithScroll`: the command palette is topmost, then
the context menu, then a modal. A divider grab and an overlay never coexist (`wellFormed`).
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
  /-- The next pointer-up belongs to an outside press that already dismissed or trapped an overlay.
  Without this, that release would be delivered to content as an unpaired click. -/
  swallowNextPointerUp : Bool := false
  deriving Repr, DecidableEq

namespace ShellControllerState

/-- A modal, the command palette, or a context menu is covering the shell. -/
@[inline] def hasOverlay (s : ShellControllerState) : Bool :=
  s.modalOpen || s.paletteOpen || s.contextMenuOpen

/-- A live divider grab only exists when nothing is covering the shell. -/
def wellFormed (s : ShellControllerState) : Prop :=
  s.activeDividerDrag = true → s.hasOverlay = false

/-- Advance the shell clock. `rawNowMs` may go backwards; the stored clock never does. -/
def stepClock (s : ShellControllerState) (rawNowMs : Nat) : ShellControllerState × Nat :=
  let nowMs := max s.lastClockMs rawNowMs
  ({ s with lastClockMs := nowMs }, nowMs)

@[inline] def toggleTheme (s : ShellControllerState) : ShellControllerState :=
  { s with darkTheme := !s.darkTheme }

/-- Open the palette (topmost layer) and drop any divider grab. -/
@[inline] def openPalette (s : ShellControllerState) : ShellControllerState :=
  { s with paletteOpen := true, activeDividerDrag := false, swallowNextPointerUp := false }

/-- Open a context menu and drop any divider grab. -/
@[inline] def openContextMenu (s : ShellControllerState) : ShellControllerState :=
  { s with contextMenuOpen := true, activeDividerDrag := false, swallowNextPointerUp := false }

/-- Open a modal and drop any divider grab. -/
@[inline] def openModal (s : ShellControllerState) : ShellControllerState :=
  { s with modalOpen := true, activeDividerDrag := false, swallowNextPointerUp := false }

/-- Focus loss or pointer leave cancels a divider grab and any pending swallowed release. -/
@[inline] def onBlurOrLeave (s : ShellControllerState) : ShellControllerState :=
  { s with activeDividerDrag := false, swallowNextPointerUp := false }

/-- Primary pointer press. An open overlay never leaks to `.content` or `.divider`.
`insideTopOverlay` hits the topmost layer (palette, else context menu, else modal).
An outside press on the palette or a context menu closes that layer and swallows the
matching pointer-up. A modal is focus-trapped: the press is swallowed and the modal stays.
With no overlay, a divider hit starts a grab; everything else is content.
A stale grab is cleared before routing. -/
def routePointerDown (s : ShellControllerState) (insideTopOverlay : Bool) (onDivider : Bool) :
    ShellControllerState × ShellRouteTarget :=
  if s.hasOverlay then
    if insideTopOverlay then
      ({ s with activeDividerDrag := false, swallowNextPointerUp := false }, .overlay)
    else if s.paletteOpen then
      ({ s with paletteOpen := false, activeDividerDrag := false, swallowNextPointerUp := true }, .swallowed)
    else if s.contextMenuOpen then
      ({ s with contextMenuOpen := false, activeDividerDrag := false, swallowNextPointerUp := true }, .swallowed)
    else
      ({ s with activeDividerDrag := false, swallowNextPointerUp := true }, .swallowed)
  else if onDivider then
    ({ s with activeDividerDrag := true, swallowNextPointerUp := false }, .divider)
  else
    ({ s with activeDividerDrag := false, swallowNextPointerUp := false }, .content)

/-- Pointer motion. A divider grab wins; a well-formed overlay state has no grab, so the overlay
takes the move. -/
def routePointerMove (s : ShellControllerState) : ShellRouteTarget :=
  if s.activeDividerDrag then .divider
  else if s.hasOverlay then .overlay
  else .content

/-- Pointer release. A release paired with an outside overlay press is swallowed and never
becomes a content click. Otherwise a divider grab ends, and an open overlay keeps the release. -/
def routePointerUp (s : ShellControllerState) : ShellControllerState × ShellRouteTarget :=
  if s.swallowNextPointerUp then
    ({ s with swallowNextPointerUp := false, activeDividerDrag := false }, .swallowed)
  else if s.activeDividerDrag then
    ({ s with activeDividerDrag := false }, .divider)
  else if s.hasOverlay then
    (s, .overlay)
  else
    (s, .content)

/-- Wheel. The palette is topmost and keeps the wheel. A context menu swallows it.
A modal keeps it. Otherwise it scrolls content. -/
def routeWheel (s : ShellControllerState) : ShellRouteTarget :=
  if s.paletteOpen then .overlay
  else if s.contextMenuOpen then .swallowed
  else if s.modalOpen then .overlay
  else .content

/-- Key. While an overlay is open, a release (`pressed = false`) stays on the overlay and does not
peel a layer. Escape on a press, with no IME preedit, dismisses one layer: palette, then context
menu, then modal. Escape with an active preedit is delivered to the overlay so
`CommandPalette.onKey` can clear the preedit without closing the palette. Any other key stays
on the overlay. With no overlay the key reaches content. -/
def routeKey (s : ShellControllerState) (pressed : Bool) (isEscape : Bool) (hasPreedit : Bool := false) :
    ShellControllerState × ShellRouteTarget :=
  if s.hasOverlay then
    if !pressed then
      (s, .overlay)
    else if isEscape && !hasPreedit then
      if s.paletteOpen then
        ({ s with paletteOpen := false }, .swallowed)
      else if s.contextMenuOpen then
        ({ s with contextMenuOpen := false }, .swallowed)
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

/-- Scrollbar fade clock, plus the single frame that erases a thumb whose opacity just hit `0`.
`needsAnimationTick` goes false on the sample where opacity becomes `0`, which would otherwise
leave the last thumb painted (a ghost). `prevThumbVisible` requests that removal frame once;
the following poll, with `prevThumbVisible = false`, stays idle.
`OverlayScrollbarState` has no overflow bit, so overflow is assumed (`hasOverflow := true`).
The predicate is already `false` when `lastScrollMs` is `none`. A drag or right-edge hover pins
the thumb (`0` fade wakeups). -/
@[inline] def scrollbarFadeActive (sb : AppShell.OverlayScrollbarState) (nowMs : Nat)
    (activeScrollbarDrag : Bool := false) (prevThumbVisible : Bool := false) : Bool :=
  let anim := sb.needsAnimationTick true nowMs activeScrollbarDrag
  let nowVisible := sb.opacity true nowMs activeScrollbarDrag > 0
  anim || (prevThumbVisible && !nowVisible)

/-- Shell-level idle check: coasting, the scrollbar fade clock (including ghost-thumb removal),
a spinner, or a transition, or else a fresh input / async payload. -/
def needsFrameFromShell (sp : AppShell.ScrollPhysics) (sb : AppShell.OverlayScrollbarState)
    (nowMs : Nat)
    (activeScrollbarDrag prevThumbVisible spinnerActive transitionActive hasInputEvent hasAsyncData : Bool) :
    Bool :=
  needsFrame
    (needsAnimationTick sp.coasting
      (scrollbarFadeActive sb nowMs activeScrollbarDrag prevThumbVisible)
      spinnerActive transitionActive)
    hasInputEvent hasAsyncData

end LeanUI.Kit.ShellController
