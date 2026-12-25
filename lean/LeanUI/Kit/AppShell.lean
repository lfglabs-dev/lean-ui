import LeanUI.FrameStats
import LeanUI.Defs
import LeanUI.Style
import LeanUI.Layout
import LeanUI.Scene
import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
import LeanUI.Kit.Selection
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.Toolbar
import LeanUI.Kit.ContextMenu
import LeanUI.Kit.CommandPalette
/-!
# LeanUI.Kit.AppShell — Resizable `220px` Frosted Shell, Touchpad `1.65x` / Wheel `3.5x` Physics & Overlays

Provides the opinionated application shell shared across Orb, Scribe, Folio Photos, Fuji Bridge,
and Murmure:
- **Resizable `220px` sidebar** (`160..420px`, `±4px` divider grab band with `ew-resize` cursor `26`,
  double-click divider within `400ms` resets immediately to `220px`).
- **Sub-pixel touchpad `1.65x` / wheel `3.5x` kinetic scroll physics** (`ScrollPhysics`) matching
  Orb's Dec 2026 Cursor-grade inertial scrolling with immediate hold/axis_stop braking.
- **Unified scene composition** (`composeAppShellScene`):
  1. Frosted left sidebar (`#121313` @ `78%` `0xC7` Dark / `#F6F6F4` @ `86%` `0xDB` Light) + `1px`
     `pal.borderSubtle` vertical divider.
  2. Opaque `100%` main stage (`#141414` / `#FFFFFF` Operational, `#131110` / `#FBFAF6` Editorial,
     or `#0B0B0C` Darkroom) — supporting declarative `WidgetNode` stage trees, custom raw `Prim`
     layers (such as `VirtualMasonryGrid` or `Prim.image` WPE WebView zero-copy DMA-BUF slot `0`),
     or both!
  3. Floating adaptive Dark/Light `ContextMenu` panels (up to 3 cascading levels).
  4. Full-window `560px` `CommandPalette` modal overlay (`Cmd+K` / `Cmd+Shift+F`).
-/
namespace LeanUI.Kit.AppShell

open LeanUI
open LeanUI.Kit
open LeanUI.Kit.Theme
open LeanUI.Kit.SidebarTree
open LeanUI.Kit.ContextMenu
open LeanUI.Kit.CommandPalette

def sidebarDefaultWidthPx : Nat := 220
def sidebarMinWidthPx : Nat := 160
def sidebarMaxWidthPx : Nat := 420
def dividerGrabHalfWidthPx : Nat := 4
def dividerDoubleClickWindowMs : Nat := 400

/-- Clamp a logical sidebar width into `[160..420]`. -/
@[inline] def clampSidebarWidth (w : Nat) : Nat :=
  max sidebarMinWidthPx (min sidebarMaxWidthPx w)

/-- Mutable shell geometry & divider-drag state. -/
structure ShellLayoutState where
  sidebarVisible : Bool := true
  sidebarWidthPx : Nat := sidebarDefaultWidthPx
  resizingDivider : Bool := false
  lastDividerClickMs : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace ShellLayoutState

/-- Effective logical sidebar width (`0` when hidden). -/
@[inline] def effectiveSidebarWidthPx (st : ShellLayoutState) : Nat :=
  if st.sidebarVisible then clampSidebarWidth st.sidebarWidthPx else 0

/-- Effective device-pixel sidebar width at `scale120`. -/
@[inline] def effectiveSidebarWidthDev (st : ShellLayoutState) (scale120 : Nat) : Nat :=
  let scale := if scale120 == 0 then 120 else scale120
  (roundDev scale (pxToSub st.effectiveSidebarWidthPx)).toNat

/-- Whether logical X coordinate `lx` lies within `±4px` of the visible sidebar divider. -/
@[inline] def nearDivider (st : ShellLayoutState) (lx : Int) : Bool :=
  if !st.sidebarVisible then false
  else (lx - (st.effectiveSidebarWidthPx : Int)).natAbs ≤ dividerGrabHalfWidthPx

/-- Toggle sidebar visibility (`Cmd+B` / topbar sidebar button). -/
@[inline] def toggleSidebar (st : ShellLayoutState) : ShellLayoutState :=
  { st with sidebarVisible := !st.sidebarVisible, resizingDivider := false }

/-- Handle primary button press/release on the divider (including double-click reset to `220px`).
Returns `(nextState, consumed)`. -/
def onDividerButton (st : ShellLayoutState) (lx : Int) (down : Bool) (nowMs : Nat) :
    ShellLayoutState × Bool :=
  if !down then
    if st.resizingDivider then ({ st with resizingDivider := false }, true)
    else (st, false)
  else if st.nearDivider lx then
    if st.lastDividerClickMs > 0 && nowMs - st.lastDividerClickMs ≤ dividerDoubleClickWindowMs then
      ({ st with
          sidebarWidthPx := sidebarDefaultWidthPx
          resizingDivider := false
          lastDividerClickMs := 0 }, true)
    else
      ({ st with
          resizingDivider := true
          lastDividerClickMs := nowMs }, true)
  else
    (st, false)

/-- Update `sidebarWidthPx` while dragging the divider at logical `lx`. -/
def onDividerDrag (st : ShellLayoutState) (lx : Int) : ShellLayoutState × Bool :=
  if !st.resizingDivider then (st, false)
  else
    let nextW := clampSidebarWidth (max 0 lx).toNat
    ({ st with sidebarWidthPx := nextW }, nextW != st.sidebarWidthPx)

/-- Wayland `wp_cursor_shape_device_v1` cursor override (`26` = `ew-resize`) when hovering/dragging divider. -/
@[inline] def cursorOverride (st : ShellLayoutState) (lx : Int) : Option UInt32 :=
  if st.resizingDivider || st.nearDivider lx then some 26 else none

end ShellLayoutState

/-! ## Sub-Pixel Touchpad `1.65x` / Wheel `3.5x` Kinetic Scroll Physics -/

/-- Sub-pixel scroll accumulator and kinetic coasting state (`1.65x` touchpad, `3.5x` mouse wheel,
Orb `accelerateFlickVel` supra-linear flick curve, multi-flick momentum compounding, and fast-coast
clickpad tap-to-brake). -/
structure ScrollPhysics where
  offsetPx : Nat := 0
  limitPx : Nat := 0
  remSub : Int := 0
  velPxPerMs : Float := 0.0
  prevVelPxPerMs : Float := 0.0
  prevFlickMs : Nat := 0
  lastEventMs : Nat := 0
  coasting : Bool := false
  isTouchpad : Bool := true
  brakeCaptured : Bool := false
  /-- Touchpad scroll gain, in hundredths (`165` = the historical `1.65×`). -/
  touchpadGainNum : Nat := 165
  /-- Discrete mouse-wheel scroll gain, in hundredths (`350` = the historical `3.5×`). -/
  wheelGainNum : Nat := 350
  deriving Repr, Inhabited

namespace ScrollPhysics

/-- Supra-linear flick acceleration curve matching Orb `WpeShell.accelerateFlickVel` & `host_input.c` (`±24 px/ms` cap). -/
def accelerateFlickVel (v : Float) : Float :=
  let speed := Float.abs v
  let boosted :=
    if speed > 0.55 then
      let t := (speed - 0.55) / 1.8
      let gain := 1.0 + 0.42 * (if t < 2.4 then t else 2.4)
      v * gain
    else v
  max (-24.0) (min 24.0 boosted)

/-- Continuous sub-pixel scroll offset in `SubPx` (`1/64` logical px), clamped to `[0, limitPx * 64]`. -/
@[inline] def offsetSub (sp : ScrollPhysics) : SubPx :=
  let limSub : Int := Int.ofNat (sp.limitPx * subPerPx)
  let rawSub : Int := Int.ofNat sp.offsetPx * (subPerPx : Int) + sp.remSub
  (max 0 (min rawSub limSub)).toNat

/-- Current coasting speed in milli-px/ms (`1.0 px/ms == 1000`), used by `stepKineticButtonDown`. -/
@[inline] def speedMilliPxPerMs (sp : ScrollPhysics) : Nat :=
  (Float.abs sp.velPxPerMs * 1000.0).toUInt64.toNat

/-- Update `limitPx` from a `SubPx` scroll limit (`limitSub`), clamping `offsetPx` and `remSub` cleanly
when content shrinks so `offsetSub ≤ limitSub` always holds. -/
def withLimitSub (sp : ScrollPhysics) (limitSub : SubPx) : ScrollPhysics :=
  let limPx : Nat := (limitSub + subPerPx - 1) / subPerPx
  let clampedSub : Nat := min sp.offsetSub limitSub
  let nextPx : Nat := clampedSub / subPerPx
  let nextRem : Int := Int.ofNat (clampedSub % subPerPx)
  if sp.offsetPx > limPx || sp.offsetSub > limitSub then
    { sp with limitPx := limPx, offsetPx := nextPx, remSub := nextRem }
  else
    { sp with limitPx := limPx }

/-- Directly jump to an exact `offSub` (`Event.scrollTo` thumb/track drag), immediately cancelling
any active kinetic coasting and zeroing stale flick momentum. -/
def setOffsetSub (sp : ScrollPhysics) (limitSub offSub : SubPx) : ScrollPhysics :=
  let limPx : Nat := (limitSub + subPerPx - 1) / subPerPx
  let clampedSub : Nat := min limitSub offSub
  { sp with
    limitPx := limPx
    offsetPx := clampedSub / subPerPx
    remSub := Int.ofNat (clampedSub % subPerPx)
    velPxPerMs := 0.0
    prevVelPxPerMs := 0.0
    prevFlickMs := 0
    coasting := false
    brakeCaptured := false }

/-- Touchpad scale (`touchpadGainNum / 100`, `165` = `1.65×`) vs discrete mouse wheel scale
(`wheelGainNum / 100`, `350` = `3.5×`), zeroing `remSub` at top/bottom limits so reversing direction
never incurs dead-travel lag, and recording same-direction active coasting momentum for multi-flick
compounding (`Orb` `WpeShell`). -/
def applyScrollDelta (sp : ScrollPhysics) (dySub : Int) (nowMs : Nat) (isTouchpad : Bool := true) :
    ScrollPhysics :=
  let multNum : Int := Int.ofNat (if isTouchpad then sp.touchpadGainNum else sp.wheelGainNum)
  let scaledSub : Int := (dySub * multNum) / 100
  let limSub : Int := Int.ofNat (sp.limitPx * subPerPx)
  let rawSub : Int := Int.ofNat sp.offsetPx * (subPerPx : Int) + sp.remSub + scaledSub
  let clampedSub : Int := max 0 (min rawSub limSub)
  let clampedPx : Nat := (clampedSub / (subPerPx : Int)).toNat
  let nextRem : Int := clampedSub - Int.ofNat clampedPx * (subPerPx : Int)
  let dtMs : Nat := if sp.lastEventMs > 0 && nowMs > sp.lastEventMs then min 64 (nowMs - sp.lastEventMs) else 16
  let rawInstVel : Float := Float.ofInt scaledSub / (64.0 * Float.ofNat (max 2 dtMs))
  let instVel : Float := max (-24.0) (min 24.0 rawInstVel)
  let (prevVel, prevMs) : Float × Nat :=
    if sp.coasting then
      if isTouchpad && !(sp.velPxPerMs * instVel < 0.0) then (sp.velPxPerMs, nowMs)
      else (0.0, 0)
    else if isTouchpad && sp.prevFlickMs > 0 && sp.prevVelPxPerMs * instVel < 0.0 then
      (0.0, 0)
    else
      (sp.prevVelPxPerMs, sp.prevFlickMs)
  let isLiftDip : Bool :=
    !sp.coasting && isTouchpad && Float.abs sp.velPxPerMs ≥ 0.06 &&
    Float.abs instVel < Float.abs sp.velPxPerMs * 0.35 &&
    sp.velPxPerMs * instVel ≥ 0.0 && dtMs ≤ 45
  let blendedVel : Float :=
    if !isTouchpad then 0.0
    else if isLiftDip then sp.velPxPerMs * 0.85
    else if !sp.coasting && sp.lastEventMs > 0 && nowMs - sp.lastEventMs ≤ 120 then
      sp.velPxPerMs * 0.45 + instVel * 0.55
    else instVel
  { sp with
    offsetPx := clampedPx
    remSub := nextRem
    velPxPerMs := blendedVel
    prevVelPxPerMs := prevVel
    prevFlickMs := prevMs
    lastEventMs := nowMs
    coasting := false
    isTouchpad := isTouchpad
    brakeCaptured := false }

/-- Handle `Event.scrollStop`: launch kinetic coasting with Orb's supra-linear flick acceleration &
multi-flick momentum compounding on touchpad lift, or brake immediately to `0` on finger hold. -/
def onScrollStop (sp : ScrollPhysics) (launchInertia : Bool) (nowMs : Nat) : ScrollPhysics :=
  let gapMs := if sp.lastEventMs > 0 && nowMs > sp.lastEventMs then nowMs - sp.lastEventMs else 0
  let rawVel :=
    if sp.lastEventMs == 0 || gapMs > 115 then 0.0
    else if gapMs > 35 then sp.velPxPerMs * Float.exp (-(Float.ofNat (gapMs - 35)) / 80.0)
    else sp.velPxPerMs
  let accelVel := accelerateFlickVel rawVel
  let vel :=
    if sp.prevFlickMs > 0 && nowMs - sp.prevFlickMs ≤ 220 &&
       sp.prevVelPxPerMs * accelVel > 0.0 &&
       Float.abs sp.prevVelPxPerMs > 0.35 && Float.abs accelVel ≥ 0.55 then
      max (-24.0) (min 24.0 (accelVel + 0.75 * sp.prevVelPxPerMs))
    else accelVel
  if launchInertia && Float.abs vel ≥ 0.025 && sp.limitPx > 0 then
    { sp with
      coasting := true
      velPxPerMs := vel
      prevVelPxPerMs := 0.0
      prevFlickMs := 0
      lastEventMs := nowMs }
  else
    { sp with
      coasting := false
      velPxPerMs := 0.0
      prevVelPxPerMs := 0.0
      prevFlickMs := 0
      remSub := Int.ofNat (sp.offsetSub % subPerPx) }

/-- Advance sub-pixel kinetic coasting at `nowMs` (`~125 Hz` exponential friction `tau = 380 ms`).
Returns `(nextPhysics, subPixelMoved)` so HiDPI surfaces animate continuously at `1/64` logical px. -/
def stepCoastSub (sp : ScrollPhysics) (nowMs : Nat) : ScrollPhysics × Bool :=
  if !sp.coasting then (sp, false)
  else
    let prevSub := sp.offsetSub
    let dt := if sp.lastEventMs > 0 && nowMs > sp.lastEventMs then min 50 (nowMs - sp.lastEventMs) else 8
    let decay := Float.exp (-(Float.ofNat dt) / 380.0)
    let nextVel := sp.velPxPerMs * decay
    let stepSub : Int := (sp.velPxPerMs * Float.ofNat dt * 64.0).toInt64.toInt
    let limSub : Int := Int.ofNat (sp.limitPx * subPerPx)
    let rawSub : Int := Int.ofNat prevSub + stepSub
    let clampedSub : Int := max 0 (min rawSub limSub)
    let clampedNat : Nat := clampedSub.toNat
    let nextPx : Nat := clampedNat / subPerPx
    let nextRem : Int := Int.ofNat (clampedNat % subPerPx)
    let hitBoundary : Bool := (stepSub < 0 && clampedNat == 0) || (stepSub > 0 && clampedSub >= limSub)
    if Float.abs nextVel < 0.012 || hitBoundary then
      ({ sp with
          offsetPx := nextPx
          remSub := nextRem
          coasting := false
          velPxPerMs := 0.0
          prevVelPxPerMs := 0.0
          prevFlickMs := 0
          lastEventMs := nowMs },
       clampedNat != prevSub)
    else
      ({ sp with
          offsetPx := nextPx
          velPxPerMs := nextVel
          remSub := nextRem
          lastEventMs := nowMs },
       clampedNat != prevSub)

/-- Advance kinetic coasting at `nowMs`, reporting whether integer logical `offsetPx` changed. -/
def stepCoast (sp : ScrollPhysics) (nowMs : Nat) : ScrollPhysics × Bool :=
  let prevPx := sp.offsetPx
  let (sp', _) := sp.stepCoastSub nowMs
  (sp', sp'.offsetPx != prevPx)

/-- Primary button-down kinetic brake (`LeanUI.stepKineticButtonDown`, `>= 0.20 px/ms`):
when coasting fast, a primary clickpad tap brakes coasting cleanly and returns `consumed = true`
so moving items under the finger are never accidentally activated. -/
def onPointerButtonDown (sp : ScrollPhysics) (isPrimary : Bool) : ScrollPhysics × Bool :=
  let (captured, forwardDown) :=
    stepKineticButtonDown sp.brakeCaptured sp.coasting sp.speedMilliPxPerMs isPrimary
  if isPrimary && captured && !forwardDown then
    ({ sp with
        coasting := false
        velPxPerMs := 0.0
        prevVelPxPerMs := 0.0
        prevFlickMs := 0
        brakeCaptured := true }, true)
  else
    ({ sp with brakeCaptured := captured }, false)

/-- Matching button-up handler (`LeanUI.stepKineticButtonUp`): swallows the primary release of a
tap-to-brake press (`consumed = true`) so `tap_to_click` never activates the item under the cursor. -/
def onPointerButtonUp (sp : ScrollPhysics) (isPrimary : Bool) : ScrollPhysics × Bool :=
  let (nextCaptured, forwardUp) := stepKineticButtonUp sp.brakeCaptured isPrimary
  ({ sp with brakeCaptured := nextCaptured }, !forwardUp)

/-- Zero the scroll offset, remainder, velocity and coast while keeping the configured device gains. -/
def resetKeepingGain (sp : ScrollPhysics) : ScrollPhysics :=
  { offsetPx := 0
    limitPx := sp.limitPx
    remSub := 0
    velPxPerMs := 0.0
    prevVelPxPerMs := 0.0
    prevFlickMs := 0
    lastEventMs := 0
    coasting := false
    isTouchpad := sp.isTouchpad
    brakeCaptured := false
    touchpadGainNum := sp.touchpadGainNum
    wheelGainNum := sp.wheelGainNum }

end ScrollPhysics

/-! ## Auto-Hiding, Fade-Out & Gutter-Hover-Expanding Overlay Scrollbar (`Orb` `#2861` / `#2885` / `#2891`) -/

/-- Duration (`ms`) an overlay scrollbar stays at `100%` opacity after the last non-zero scroll move. -/
def overlayScrollbarHoldMs : Nat := 750
/-- Linear fade-out duration (`ms`) after `overlayScrollbarHoldMs` expires (`0` wakeups once faded). -/
def overlayScrollbarFadeMs : Nat := 180
/-- Pointer proximity (`px`) from the region's right edge that reveals the overlay scrollbar. -/
def overlayScrollbarNearRightPx : Nat := 48
/-- Pointer proximity (`px`) from the region's right edge that expands the thumb (`5px -> 8px`). -/
def overlayScrollbarExpandZonePx : Nat := 22
/-- Compact rounded pill thumb width (`px`). -/
def overlayScrollbarCompactWidthPx : Nat := 5
/-- Expanded rounded pill thumb width (`px`) while hovering the right gutter or dragging the thumb. -/
def overlayScrollbarExpandedWidthPx : Nat := 8

/-- Pure state machine for an auto-hiding, smooth-fading, gutter-hover-expanding overlay scrollbar. -/
structure OverlayScrollbarState where
  lastScrollMs : Option Nat := none
  pointerNearRight : Bool := false
  gutterExpanded : Bool := false
  dragging : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace OverlayScrollbarState

/-- Record a scroll offset change at `nowMs` (`moved = false` is a quiescent no-op). -/
def onScrollMoved (st : OverlayScrollbarState) (moved : Bool) (nowMs : Nat) : OverlayScrollbarState :=
  if moved then { st with lastScrollMs := some nowMs } else st

/-- Record a raw scroll delta (`dySub = 0` is a quiescent no-op). -/
@[inline] def onScrollDelta (st : OverlayScrollbarState) (dySub : Int) (nowMs : Nat) : OverlayScrollbarState :=
  st.onScrollMoved (dySub != 0) nowMs

/-- Update right-edge proximity (`48px`) and gutter expansion (`22px`) from pointer `(pxSub, pySub)`
relative to `boundsSub` (in logical `SubPx`). Touch input clears hover proximity and expansion. -/
def onPointerMoveInBounds (st : OverlayScrollbarState) (boundsSub : Rect) (pxSub pySub : Int)
    (isTouch : Bool := false) : OverlayScrollbarState :=
  if isTouch || boundsSub.w ≤ 0 || boundsSub.h ≤ 0 then
    { st with pointerNearRight := false, gutterExpanded := false }
  else
    let inBounds :=
      pxSub ≥ boundsSub.x && pxSub ≤ boundsSub.right &&
      pySub ≥ boundsSub.y && pySub ≤ boundsSub.bottom
    let nearSub : Int := Int.ofNat (pxToSub overlayScrollbarNearRightPx)
    let expSub : Int := Int.ofNat (pxToSub overlayScrollbarExpandZonePx)
    { st with
      pointerNearRight := inBounds && pxSub ≥ boundsSub.right - nearSub
      gutterExpanded := inBounds && pxSub ≥ boundsSub.right - expSub }

/-- Clear hover proximity and expansion when the pointer leaves the surface or region. -/
@[inline] def onPointerLeave (st : OverlayScrollbarState) : OverlayScrollbarState :=
  { st with pointerNearRight := false, gutterExpanded := false }

/-- Clear drag, hover proximity, and expansion on window focus loss. -/
@[inline] def onWindowBlur (st : OverlayScrollbarState) : OverlayScrollbarState :=
  { st with dragging := false, pointerNearRight := false, gutterExpanded := false }

/-- Smooth hold + linear fade curve (`255` during `[0, holdMs)`, linear `255 -> 0` over `fadeMs`, `0` after). -/
def scrollFadeOpacity (lastScrollMs : Option Nat) (nowMs : Nat) : Nat :=
  match lastScrollMs with
  | none => 0
  | some t0 =>
    let elapsed := nowMs - min nowMs t0
    if elapsed < overlayScrollbarHoldMs then 255
    else if elapsed < overlayScrollbarHoldMs + overlayScrollbarFadeMs then
      (255 * (overlayScrollbarHoldMs + overlayScrollbarFadeMs - elapsed)) / overlayScrollbarFadeMs
    else 0

/-- True when the thumb is expanded (`8px` pill + subtle gutter track) due to drag or gutter hover. -/
@[inline] def isExpanded (st : OverlayScrollbarState) (activeDrag : Bool := false) : Bool :=
  activeDrag || st.dragging || st.gutterExpanded

/-- Effective thumb width in logical pixels (`5px` compact, `8px` expanded). -/
@[inline] def thumbWidthPx (st : OverlayScrollbarState) (activeDrag : Bool := false) : Nat :=
  if st.isExpanded activeDrag then overlayScrollbarExpandedWidthPx
  else overlayScrollbarCompactWidthPx

/-- Effective overlay opacity (`0..255`), strictly `0` whenever `!hasOverflow`. -/
def opacity (st : OverlayScrollbarState) (hasOverflow : Bool) (nowMs : Nat)
    (activeDrag : Bool := false) : Nat :=
  if !hasOverflow then 0
  else if activeDrag || st.dragging || st.pointerNearRight then 255
  else scrollFadeOpacity st.lastScrollMs nowMs

/-- True iff the scrollbar is actively holding/fading after a scroll and needs timer wakeups to finish
fading out; returns `false` once faded to `0` or while pinned at `255` by hover/drag (`0` idle wakeups). -/
def needsAnimationTick (st : OverlayScrollbarState) (hasOverflow : Bool) (nowMs : Nat)
    (activeDrag : Bool := false) : Bool :=
  if !hasOverflow || activeDrag || st.dragging || st.pointerNearRight then false
  else match st.lastScrollMs with
    | none => false
    | some t0 => nowMs < t0 + overlayScrollbarHoldMs + overlayScrollbarFadeMs

end OverlayScrollbarState

/-- Emit device-pixel `Prim`s for an auto-hiding, gutter-hover-expanding overlay scrollbar using
`LeanUI.scrollbarGeometry boundsSub limitY offsetY` as the single source of truth so visual thumb
`(y, h)` and `12px` right-gutter hit/drag math in `LeanUI.Runtime` match to the sub-pixel. -/
def overlayScrollbarPrims (scale120 : Nat) (isDark : Bool) (boundsSub : Rect)
    (limitY offsetY : SubPx) (st : OverlayScrollbarState) (nowMs : Nat)
    (activeDrag : Bool := false) : Array Prim :=
  match scrollbarGeometry boundsSub limitY offsetY with
  | none => #[]
  | some geom =>
    let op := st.opacity true nowMs activeDrag
    if op == 0 then #[]
    else
      let sc := max 1 scale120
      let expanded := st.isExpanded activeDrag
      let thumbWSub : Int := Int.ofNat (pxToSub (st.thumbWidthPx activeDrag))
      let rightInsetSub : Int := Int.ofNat (pxToSub (if expanded then 2 else 3))
      let thumbXSub : Int := max boundsSub.x (boundsSub.right - thumbWSub - rightInsetSub)
      let thumbRectSub : Rect :=
        { x := thumbXSub
          y := geom.thumbRectSub.y
          w := min boundsSub.w thumbWSub
          h := geom.thumbRectSub.h }
      let thumbDev := roundRect sc thumbRectSub
      let baseAlpha : Nat :=
        if expanded then (if isDark then 0x68 else 0x58)
        else (if isDark then 0x3E else 0x36)
      let thumbAlpha : Nat := (baseAlpha * min 255 op) / 255
      if thumbAlpha == 0 then #[]
      else
        let rgbMask : Color := if isDark then 0xFFFFFF00 else 0x00000000
        let thumbCol : Color := rgbMask ||| thumbAlpha.toUInt32
        let radDev : Nat := max 2 (scaleSubPx sc (if expanded then pxToSub 4 else pxToSub 3))
        let thumbPrim := Prim.quad thumbDev thumbCol radDev 0 0
        if expanded then
          let trackAlpha : Nat := ((if isDark then 0x10 else 0x0C) * min 255 op) / 255
          if trackAlpha > 0 then
            let trackDev := roundRect sc geom.trackRectSub
            let trackCol : Color := rgbMask ||| trackAlpha.toUInt32
            #[Prim.quad trackDev trackCol 0 0 0, thumbPrim]
          else #[thumbPrim]
        else #[thumbPrim]

/-- Pure layout-extracted scrollable region metadata (`0` FFI counterpart to `Runtime.ScrollRegion`). -/
structure LayoutScrollBox where
  id : EntityId
  bounds : Rect
  limitY : SubPx
  offsetY : SubPx := 0
  textLines : List WrappedLine := []
  hasScrollbar : Bool := true
  deriving Repr, Inhabited

private def collectWrappedLinesFromBox : ComputedBox → List WrappedLine
  | .mk _ _ _ _ _ _ _ lines _ _ _ children =>
    if !lines.isEmpty then lines
    else children.foldl (fun acc c => if acc.isEmpty then collectWrappedLinesFromBox c else acc) []

/-- Extract every laid-out `WidgetNode.scrollClip` with an `EntityId` from a `(WidgetNode, ComputedBox)` pair. -/
partial def collectLayoutScrollBoxes : WidgetNode → ComputedBox → List LayoutScrollBox
  | .mk wid _ _ _ payload wChildren, box@(.mk _ _ _ contentRectSub _ _ _ _ scrollOff scrollLim _ bChildren) =>
    let selfList : List LayoutScrollBox :=
      match wid, payload, scrollLim with
      | some id, .scrollClip _, some (_, limitY) =>
        [{ id := id
           bounds := contentRectSub
           limitY := limitY
           offsetY := (scrollOff.getD (0, 0)).2
           textLines := collectWrappedLinesFromBox box
           hasScrollbar := limitY > 0 }]
      | _, _, _ => []
    let rec zipChildren : List WidgetNode → List ComputedBox → List LayoutScrollBox
      | w :: ws, b :: bs => collectLayoutScrollBoxes w b ++ zipChildren ws bs
      | _, _ => []
    selfList ++ zipChildren wChildren bChildren

/-- Shaper callback signature (`(atlas, scale120, node) -> IO (atlas, shapedNode)`), polymorphic over
`α` so `LeanUI.Kit.AppShell` stays 100% pure (`0` FFI) while specializing to `Text.GlyphAtlasCache`
at runtime via `LeanUI.Kit.Shaper.toTreeShaper`. -/
abbrev TreeShaper (α : Type) := α → Nat → WidgetNode → IO (α × WidgetNode)

/-- Shape, lay out, and lower a `WidgetNode` placed at logical `(originX, originY)` of size `(wPx, hPx)`,
also returning any `LayoutScrollBox` regions discovered in the laid-out subtree. -/
def renderPlacedWidgetWithScroll {α : Type} (shape : TreeShaper α) (atlas : α) (scale120 : Nat)
    (theme : LeanUI.Theme) (focus : FocusState) (originXPx originYPx : Int) (wPx hPx : Nat)
    (node : WidgetNode) (probe : FrameStats.Probe := none) :
    IO (α × SceneOutput × List LayoutScrollBox) := do
  let t0 ← FrameStats.start probe
  let (ac, shaped) ← shape atlas scale120 node
  let t1 ← FrameStats.start probe
  let oxSub : SubPx := pxToSub (max 0 originXPx).toNat
  let oySub : SubPx := pxToSub (max 0 originYPx).toNat
  let box := layoutNode scale120 focus.owner theme.palette.focusRing
    oxSub oySub (pxToSub (max 1 wPx)) (pxToSub (max 1 hPx)) shaped.toLayoutNode
  let t2 ← FrameStats.start probe
  let out := buildSceneFromLayout scale120 focus theme shaped box (recordNodes := false)
  let sboxes := collectLayoutScrollBoxes shaped box
  if let some ref := probe then FrameStats.addWidget ref t0 t1 t2 (← IO.monoNanosNow)
  return (ac, out, sboxes)

/-- Shape, lay out, and lower a `WidgetNode` placed at logical `(originX, originY)` of size `(wPx, hPx)`. -/
def renderPlacedWidget {α : Type} (shape : TreeShaper α) (atlas : α) (scale120 : Nat)
    (theme : LeanUI.Theme) (focus : FocusState) (originXPx originYPx : Int) (wPx hPx : Nat)
    (node : WidgetNode) (probe : FrameStats.Probe := none) : IO (α × SceneOutput) := do
  let (ac, out, _) ← renderPlacedWidgetWithScroll shape atlas scale120 theme focus originXPx originYPx wPx hPx node probe
  return (ac, out)

/-- Full declarative specification passed to `composeAppShellScene`. -/
structure AppShellFrameSpec where
  theme : LeanUI.Theme
  layout : ShellLayoutState := {}
  topbar : SidebarTopbarConfig := {}
  sidebarRows : Array SidebarRow := #[]
  sidebarSelection : SelectionState String := {}
  sidebarScrollYPx : Nat := 0
  sidebarScrollSub : Option SubPx := none
  sidebarScrollbar : OverlayScrollbarState := {}
  sidebarScrollbarDragging : Bool := false
  nowMs : Nat := 0
  inlineRename : Option InlineRenameState := none
  hoveredHitId : Option Nat := none
  spinnerPhase : Nat := 0
  stageWidget : Option WidgetNode := none
  stageCustomPrims : Array Prim := #[]
  stageCustomHitsSub : List (EntityId × Rect) := []
  contextMenu : Option ContextMenuState := none
  palette : PaletteState := {}
  paletteItems : Array PaletteItem := #[]
  focus : FocusState := {}

/-- Compose a complete `FrameView` tuple AND laid-out `LayoutScrollBox` list (including the frosted
`SidebarTree` `sidebarScrollId` region and any `stageWidget` `scrollClip` regions, masked automatically
when a `ContextMenu` or `CommandPalette` modal is open) while painting the auto-hiding, gutter-expanding
overlay scrollbar on the sidebar whenever `limitY > 0`. -/
def composeAppShellSceneWithScroll {α : Type} (shape : TreeShaper α) (atlas0 : α)
    (devW devH scale120 : Nat) (spec : AppShellFrameSpec) (probe : FrameStats.Probe := none) :
    IO ((α × Color × Scene × List (EntityId × Rect) × List EntityId) × List LayoutScrollBox) := do
  let sc := max 1 scale120
  let logW : Nat := max 1 ((devW * 120) / sc)
  let logH : Nat := max 1 ((devH * 120) / sc)
  let sbLogW : Nat := spec.layout.effectiveSidebarWidthPx
  let sbDevW : Nat := spec.layout.effectiveSidebarWidthDev sc
  let stageLogW : Nat := max 1 (logW - min logW sbLogW)
  let stageDevW : Nat := devW - min devW sbDevW
  let pal := spec.theme.palette

  let mut atlas := atlas0
  -- 1. Main stage opaque canvas backdrop (`100%` opaque `#141414`/`#FFFFFF` or `#131110`/`#FBFAF6` or `#0B0B0C`)
  let mut scene : Scene :=
    if stageDevW > 0 then
      #[.quad ⟨(sbDevW : Int), 0, (stageDevW : Int), (devH : Int)⟩ (withAlpha pal.canvas 0xFF) 0 0 0]
    else #[]
  let mut hits : List (EntityId × Rect) := []
  let mut focusOrder : List EntityId := []
  let mut scrollBoxes : List LayoutScrollBox := []

  -- 2. Frosted left sidebar + auto-hiding expanding overlay scrollbar + `1px` `borderSubtle` divider
  if spec.layout.sidebarVisible && sbLogW > 0 then
    let sbNode := buildKitSidebar spec.theme sbLogW logH spec.topbar spec.sidebarRows
      spec.sidebarSelection spec.sidebarScrollYPx spec.hoveredHitId spec.inlineRename
      spec.spinnerPhase spec.sidebarScrollSub
    let (ac1, sbOut, sbScrolls) ←
      renderPlacedWidgetWithScroll shape atlas sc spec.theme spec.focus 0 0 sbLogW logH sbNode probe
    atlas := ac1
    let sbScrollbarPrims : Array Prim :=
      match sbScrolls.find? (·.id == sidebarScrollId) with
      | some sbox =>
        overlayScrollbarPrims sc spec.theme.isDark sbox.bounds sbox.limitY sbox.offsetY
          spec.sidebarScrollbar spec.nowMs spec.sidebarScrollbarDragging
      | none => #[]
    let divW : Int := max 1 ((sc : Int) / 120)
    let divPrim : Prim := .quad ⟨max 0 ((sbDevW : Int) - divW), 0, divW, (devH : Int)⟩ pal.borderSubtle 0 0 0
    scene := scene ++ #[.clipPush ⟨0, 0, (sbDevW : Int), (devH : Int)⟩] ++
      sbOut.prims ++ sbScrollbarPrims ++ #[divPrim, .clipPop]
    hits := hits ++ sbOut.hitRegionsSub
    focusOrder := focusOrder ++ sbOut.focusableOrder
    scrollBoxes := scrollBoxes ++ sbScrolls

  -- 3. Declarative stage widget tree (header toolbar, cards, inspectors, settings)
  if let some stg := spec.stageWidget then
    if stageDevW > 0 then
      let (ac2, stgOut, stgScrolls) ← renderPlacedWidgetWithScroll shape atlas sc spec.theme spec.focus
        (sbLogW : Int) 0 stageLogW logH stg probe
      atlas := ac2
      scene := scene ++ #[.clipPush ⟨(sbDevW : Int), 0, (stageDevW : Int), (devH : Int)⟩] ++
        stgOut.prims ++ #[.clipPop]
      hits := hits ++ stgOut.hitRegionsSub
      focusOrder := focusOrder ++ stgOut.focusableOrder
      scrollBoxes := scrollBoxes ++ stgScrolls

  -- 4. Custom high-throughput stage primitives (`VirtualMasonryGrid`, `Prim.image` WPE DMA-BUF, Lightbox)
  if !spec.stageCustomPrims.isEmpty then
    scene := scene ++ spec.stageCustomPrims
  if !spec.stageCustomHitsSub.isEmpty then
    hits := hits ++ spec.stageCustomHitsSub

  -- 5. Floating adaptive Dark/Light `ContextMenu` panels (up to 3 cascading levels, painter's Z-order on top)
  if let some cm := spec.contextMenu then
    let panels := buildContextMenuPanels spec.theme cm (logW : Int) (logH : Int)
    let mut menuHits : List (EntityId × Rect) := []
    for (r, pNode) in panels do
      let (acM, mOut) ← renderPlacedWidget shape atlas sc spec.theme spec.focus
        r.x r.y r.w.toNat r.h.toNat pNode probe
      atlas := acM
      scene := scene ++ mOut.prims
      menuHits := menuHits ++ mOut.hitRegionsSub
    -- Mask background stage/sidebar hit & scroll regions while context menu is open (Bug L8 / ScrollReachabilitySpec)
    hits := menuHits
    scrollBoxes := []

  -- 6. Full-window `560px` `CommandPalette` modal overlay (`Cmd+K` / `Cmd+Shift+F`)
  if spec.palette.isOpen then
    let palNode := buildCommandPaletteWidget spec.theme logW logH spec.palette spec.paletteItems
    let (acP, pOut) ← renderPlacedWidget shape atlas sc spec.theme spec.focus 0 0 logW logH palNode probe
    atlas := acP
    scene := scene ++ pOut.prims
    -- While modal palette is open, palette hit regions take exclusive top priority
    hits := pOut.hitRegionsSub
    focusOrder := pOut.focusableOrder
    scrollBoxes := []

  return ((atlas, 0x00000000, scene, hits, focusOrder), scrollBoxes)

/-- Compose a complete `(atlas, clearColor, scene, hitRegionsSub, focusableOrder)` tuple (definitionally
equal to `Runtime.FrameView` when `α = Text.GlyphAtlasCache`) for an `AppShellFrameSpec` at device buffer
`(devW, devH)` and fractional scale `scale120`:
- Clears `0x00000000` so the frosted sidebar (`0xC7` Dark / `0xDB` Light) composites over Wayland
  compositor blur, while painting the `100%` opaque main-stage background behind `stageWidget` /
  `stageCustomPrims`! -/
def composeAppShellScene {α : Type} (shape : TreeShaper α) (atlas0 : α)
    (devW devH scale120 : Nat) (spec : AppShellFrameSpec) (probe : FrameStats.Probe := none) :
    IO (α × Color × Scene × List (EntityId × Rect) × List EntityId) := do
  let (fv, _) ← composeAppShellSceneWithScroll shape atlas0 devW devH scale120 spec probe
  return fv

end LeanUI.Kit.AppShell
