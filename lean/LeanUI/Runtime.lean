import LeanUI.Defs
import LeanUI.Kernel
import LeanUI.Scene
import LeanUI.FFI
import LeanUI.Wayland
import LeanUI.Cocoa
import LeanUI.Text
import LeanUI.Vulkan
/-!
# LeanUI.Runtime — Single-owner UI state store, damage-gated event loop & `--headless-golden`

Composes `LeanUI.Wayland`, `LeanUI.Text`, `LeanUI.Vulkan`, and the kernel-verified `LeanUI.Kernel`
functions (`Damage.add`, `needsRedraw`, `hitTest`, `FocusState`, `scrollStep`, `focusBorder`,
`focusBorderDamage`, `resizeSub`, `bufferSize`) into a damage-gated runtime with `0` redraws
when quiescent (`needsRedraw damage == false`) and a deterministic `--headless-golden <output.png>`
runner.
-/
namespace LeanUI.Runtime

/-- Re-export shared text-input entity predicate from `LeanUI.Defs`. -/
@[inline] abbrev isTextInputEntity := LeanUI.isTextInputEntity

def cycleFocusRuntime (focusState : FocusState) (order : List EntityId) : FocusState :=
  let admitted := order.filter focusState.admits
  match admitted with
  | [] => focusState
  | first :: _ =>
    match focusState.owner with
    | none => focusState.request first
    | some current =>
      let rec next : List EntityId → Option EntityId
        | [] => none
        | [x] => if x == current then some first else none
        | x :: y :: rest => if x == current then some y else next (y :: rest)
      focusState.request ((next admitted).getD first)

/-- CLI options parsed by `parseRuntimeArgs`. -/
structure RuntimeConfig where
  headlessGolden : Option System.FilePath := none
  /-- Render offscreen without connecting to a compositor. -/
  headless : Bool := false
  /-- Requested GPU backend mode (`auto`, `disabled`, `present`, `instanced`, `lavapipe`). -/
  gpuMode : Vulkan.GpuModeRequest := .auto
  /-- Offscreen Vulkan readback directory (CI differential parity harness only). -/
  gpuReadbackDir : Option System.FilePath := none
  width : Nat := 1280
  height : Nat := 800
  scale120 : Nat := 120
  darkTheme : Bool := true
  maxFrames : Nat := 1
  fontPattern : String := "IBM Plex Sans,Inter,sans-serif"
  title : String := "Orb Desktop"
  deriving Repr, Inhabited

/-- Parse CLI arguments (`--headless-golden <path>`, `--headless`, `--no-gpu`, `--gpu`,
`--gpu=present`, `--gpu=instanced`, `--gpu=lavapipe`, `--gpu-readback <dir>`, `--width <px>`,
`--height <px>`, `--scale120 <n>`, `--light`, `--dark`, `--frames <n>`). -/
def parseRuntimeArgs (args : List String) : RuntimeConfig :=
  let rec loop (rem : List String) (cfg : RuntimeConfig) : RuntimeConfig :=
    match rem with
    | [] => cfg
    | "--headless-golden" :: path :: rest =>
      loop rest { cfg with headlessGolden := some path }
    | "--headless" :: rest =>
      loop rest { cfg with headless := true }
    | "--no-gpu" :: rest =>
      loop rest { cfg with gpuMode := .disabled }
    | "--gpu" :: rest =>
      loop rest { cfg with gpuMode := .instanced }
    | "--gpu=present" :: rest =>
      loop rest { cfg with gpuMode := .present }
    | "--gpu=instanced" :: rest =>
      loop rest { cfg with gpuMode := .instanced }
    | "--gpu=lavapipe" :: rest =>
      loop rest { cfg with gpuMode := .lavapipe }
    | "--gpu-readback" :: dir :: rest =>
      loop rest { cfg with gpuReadbackDir := some dir }
    | "--width" :: w :: rest =>
      loop rest { cfg with width := w.toNat?.getD cfg.width }
    | "--height" :: h :: rest =>
      loop rest { cfg with height := h.toNat?.getD cfg.height }
    | "--scale120" :: s :: rest =>
      loop rest { cfg with scale120 := s.toNat?.getD cfg.scale120 }
    | "--light" :: rest =>
      loop rest { cfg with darkTheme := false }
    | "--dark" :: rest =>
      loop rest { cfg with darkTheme := true }
    | "--frames" :: n :: rest =>
      loop rest { cfg with maxFrames := n.toNat?.getD cfg.maxFrames }
    | _ :: rest =>
      loop rest cfg
  loop args {}

structure ScrollRegion where
  id : EntityId
  bounds : Rect
  limitY : SubPx
  offsetY : SubPx := 0
  textLines : List WrappedLine := []
  hasScrollbar : Bool := true
  deriving Inhabited

/-- Active pointer drag state for an overlay scrollbar thumb or track-jump drag. -/
structure ScrollbarDragState where
  regionId : EntityId
  grabOffsetSub : Int
  lastPy : Int
  geom : ScrollbarGeometry
  /-- Offset last emitted via `.scrollTo` by this drag (used to detect external `offsetY` jumps). -/
  lastDispatchedOffset : Option SubPx := none
  deriving DecidableEq, Repr, Inhabited

/-- Refresh an active scrollbar drag's geometry against the latest `scrollRegions` produced by
`view`: clears the drag if its region vanished, is excluded by `admits`, hid its scrollbar, became
non-scrollable (`limitY == 0`), or lost positive thumb travel (`travelSub ≤ 0`), and rebases
`grabOffsetSub` against the displayed thumb whenever track/content metrics changed OR `r.offsetY`
diverged from `lastDispatchedOffset` so shrinking content or external jumps never reverse drag direction. -/
def reconcileScrollbarDrag (drag? : Option ScrollbarDragState)
    (scrollRegions : List ScrollRegion) (admits : EntityId → Bool := fun _ => true) :
    Option ScrollbarDragState :=
  drag?.bind fun drag =>
    if !admits drag.regionId then none
    else (scrollRegions.find? (·.id == drag.regionId)).bind fun r =>
      if !r.hasScrollbar then none
      else (scrollbarGeometry r.bounds r.limitY r.offsetY).bind fun geom =>
        if !geom.isDraggable then none
        else if geom.sameTrackMetrics drag.geom && drag.lastDispatchedOffset.all (· == r.offsetY) then
          some { drag with geom }
        else
          some {
            drag with
            geom
            grabOffsetSub := drag.lastPy - geom.thumbRectSub.y
            lastDispatchedOffset := some r.offsetY
          }

/-- Find the topmost draggable `ScrollRegion` (`travelSub > 0`) admitted by `admits` with a visible
scrollbar whose right-edge gutter contains `(px, py)`. -/
def hitTestScrollbar (regions : List ScrollRegion) (px py : Int)
    (admits : EntityId → Bool := fun _ => true) :
    Option (ScrollRegion × ScrollbarGeometry) :=
  regions.foldl (fun acc r =>
    if !r.hasScrollbar || !admits r.id then acc
    else match scrollbarGeometry r.bounds r.limitY r.offsetY with
    | some g => if g.isDraggable && g.trackRectSub.contains px py then some (r, g) else acc
    | none => acc) none

abbrev FrameView := Text.GlyphAtlasCache × Color × Scene × List (EntityId × Rect) × List EntityId

/-- Text-input owner standing for `runWindow`'s `externalTextFocus`, an editable element the app
    draws itself (no widget has this id). -/
def externalTextOwner : EntityId := 0xFFFF_FFFF_FFFF

/-- Single-owner UI state store driving layout, focus, scroll, damage, text atlas, and Vulkan. -/
structure RuntimeState (σ : Type) where
  app : σ
  wayland : Wayland.WaylandClient := {}
  /-- macOS window (`window == 0` elsewhere): `wayland` then stays a headless client that only
      carries the size and scale, and frames go to `FFI.cocoaPresent`. -/
  cocoa : Cocoa.CocoaWindow := {}
  vulkan : Vulkan.VulkanContext := {}
  atlas : Text.GlyphAtlasCache := {}
  primaryFont : Text.FontHandle := { fontId := 1, facePtr := 0, pattern := "IBM Plex Sans,Inter,sans-serif" }
  monoFont : Text.FontHandle := { fontId := 2, facePtr := 0, pattern := "Lilex Nerd Font,Lilex,IBM Plex Mono,DejaVu Sans Mono,monospace" }
  boldFont : Text.FontHandle := { fontId := 3, facePtr := 0, pattern := "IBM Plex Sans,Inter,sans-serif:weight=bold" }
  mediumFont : Text.FontHandle := { fontId := 4, facePtr := 0, pattern := "IBM Plex Sans,Inter,sans-serif:weight=medium" }
  semiboldFont : Text.FontHandle := { fontId := 5, facePtr := 0, pattern := "IBM Plex Sans,Inter,sans-serif:weight=demibold" }
  focus : FocusState := {}
  /-- Keyboard-initiated focus ring visibility (`:focus-visible`). True on Tab/Shift+Tab, false on pointer click. -/
  focusVisible : Bool := true
  windowFocused : Bool := true
  lastImeOwner : Option EntityId := none
  /-- Caret rectangle last sent with `zwp_text_input_v3.set_cursor_rectangle`. -/
  lastImeRect : Option Rect := none
  lastImeContext : String := ""
  /-- Set when an intra-batch focus/context switch occurred so `runWindow` cycles `zwp_text_input_v3`
      even if focus returns to the same `EntityId` within the same `pumpEvents` batch. -/
  imeCyclePending : Bool := false
  hoveredEntity : Option EntityId := none
  /-- Latest surface-local logical pointer position (`SubPx`), cleared on `.pointerLeave` and used
      to reconcile `hoveredEntity` whenever `stepFrameWithRegions` publishes updated `hitRegions`. -/
  lastPointerSub : Option (Int × Int) := none
  /-- Pointer coordinate already granted one post-publication hover repaint in the current pointer/layout
      epoch (prevents infinite oscillation on pathological hover-mutating views, `Quorum Q6-8`). -/
  hoverReconciledFor : Option (Int × Int) := none
  hitRegions : List (EntityId × Rect) := []
  scrollRegions : List ScrollRegion := []
  activeScrollbarDrag : Option ScrollbarDragState := none
  focusableOrder : List EntityId := []
  /-- Focus target just requested by `focusChange` before the next `view` pass rebuilds `focusableOrder`. -/
  pendingFocusTarget : Option EntityId := none
  pressedEntity : Option EntityId := none
  scrollOffsetSub : Nat := 0
  contentHeightSub : Nat := 64000
  damage : Damage := none
  /-- Explicit full-repaint override (set by `markFullDamage`, resize, scale; cleared on render). -/
  forceFullRepaint : Bool := false
  /-- Monotonic per-runtime session identifier (never reused across `initRuntimeOn` calls). -/
  sessionId : UInt64 := 0
  framesRendered : Nat := 0
  quiescentSkips : Nat := 0
  /-- Previous declarative widget root, for fine-grained subtree damage. -/
  prevWidgetRoot : Option WidgetNode := none
  /-- Frames whose damage was narrowed by `cullSubtreeDamage` instead of a full repaint. -/
  subtreeCullCount : Nat := 0
  presentCount : Nat := 0
  frameCallbackSkips : Nat := 0
  lastFrameTotalNs : UInt64 := 0
  /-- Passed to instrumented view builders only while logging live frames. -/
  frameStats : FrameStats.Probe := none
  running : Bool := true

namespace RuntimeState

variable {σ : Type}

/-- Full viewport rectangle in device pixels. -/
def viewportDeviceRect (rt : RuntimeState σ) : Rect :=
  let (bw, bh) := rt.wayland.deviceBufferSize
  { x := 0, y := 0, w := (bw : Int), h := (bh : Int) }

/-- Mark a device-pixel `rect` dirty using `Damage.add`. -/
@[inline] def markDirty (rt : RuntimeState σ) (rect : Rect) : RuntimeState σ :=
  { rt with damage := Damage.add rt.damage rect }

/-- Mark the entire viewport dirty and force a full repaint (bypassing incremental scene diffing). -/
@[inline] def markFullDamage (rt : RuntimeState σ) : RuntimeState σ :=
  { rt.markDirty rt.viewportDeviceRect with forceFullRepaint := true }

/-- Narrow `rt.damage` to the dirty subtree of `next` against `prevWidgetRoot`.
An all-clean tree (`cullSubtreeDamage` = `none` and no prior damage) leaves
`needsRedraw = false`. A dirty subtree unions both old and new outward device rects.
Pass `full := true` to keep a viewport-sized repaint (resize, scale, first frame). -/
def applySubtreeDamage (rt : RuntimeState σ) (next : WidgetNode)
    (prevLayout nextLayout : Rect) (full : Bool := false) : RuntimeState σ :=
  if full || rt.forceFullRepaint then
    { rt with prevWidgetRoot := some next }
  else
    let (tree, dirty) :=
      diffWidgetTreesToDamage rt.wayland.scale120 rt.prevWidgetRoot next (prevLayout, nextLayout)
    let culled := sceneDiffDamage rt.wayland.scale120 tree
    if !dirty && rt.damage.isNone then
      { rt with prevWidgetRoot := some next, damage := none }
    else
      let damage' := match culled with
        | none => rt.damage
        | some r => Damage.add rt.damage r
      { rt with
        prevWidgetRoot := some next
        damage := damage'
        subtreeCullCount := rt.subtreeCullCount + 1 }

/-- Device-pixel rect for a hit-testable entity, falling back to `viewportDeviceRect`. -/
def entityDeviceRect (rt : RuntimeState σ) (id : EntityId) : Rect :=
  match rt.hitRegions.find? (·.1 == id) with
  | some (_, r) => roundRectOut rt.wayland.scale120 r
  | none => rt.viewportDeviceRect

/-- Whether `id` is admitted by the active modal trap and present in the latest published
`focusableOrder` (or was just requested by `focusChange` via `pendingFocusTarget` before the next `view`). -/
@[inline] def isFocusPresent (rt : RuntimeState σ) (id : EntityId) : Bool :=
  rt.focus.admits id && (rt.focusableOrder.contains id || rt.pendingFocusTarget == some id)

/-- Active `LeanUI.Kit` modal text-input owner (`InlineRename` `810098` or `CommandPalette` `910000`)
    when hosted inside the innermost active modal trap (`focus.traps.head?`) and present in focus order.
    Prefers an explicit `pendingFocusTarget` inside the trap before the trap's primary listed input (`Muse F3`). -/
@[inline] def modalKitTextOwner (rt : RuntimeState σ) : Option EntityId :=
  match rt.focus.traps with
  | inner :: _ =>
    match rt.pendingFocusTarget.filter (fun id =>
        isKitModalTextInputEntity id && inner.contains id && rt.isFocusPresent id) with
    | some id => some id
    | none => inner.find? (fun id => isKitModalTextInputEntity id && rt.isFocusPresent id)
  | [] => none

/-- Unified native text/IME owner: the focused `isTextInputEntity` when present, falling back to an
    active `LeanUI.Kit` modal text input (`910000` / `810098`) even while `Tab`-browsing modal rows. -/
@[inline] def effectiveTextOwner (rt : RuntimeState σ) : Option EntityId :=
  match rt.focus.owner.filter (fun id => isTextInputEntity id && rt.isFocusPresent id) with
  | some id => some id
  | none => rt.modalKitTextOwner

/-- Update modal focus traps via `FocusState.setTraps` (evicting any disallowed `focus.owner`,
retiring any `LeanUI.Kit` modal text-input owner once it leaves the innermost active modal trap,
and auto-focusing the innermost modal trap's primary text-input entity when opening a modal with
no admitted owner); whenever traps or focus ownership change, cancel any active scrollbar drag /
disallowed press and damage the viewport. -/
def applyFocusTraps (rt : RuntimeState σ) (traps' : List (List EntityId)) : RuntimeState σ :=
  let keepKitModal (id : EntityId) : Bool :=
    !isKitModalTextInputEntity id ||
      match traps' with
      | inner :: _ => inner.contains id
      | [] => false
  let raw0 := rt.focus.setTraps traps'
  let rawFocus : FocusState := { raw0 with owner := raw0.owner.filter keepKitModal }
  let autoModalInput : Option EntityId :=
    if traps' != rt.focus.traps && rawFocus.owner.isNone then
      match traps' with
      | inner :: _ => inner.find? isTextInputEntity
      | [] => none
    else none
  let focus' := match autoModalInput with
    | some tid => rawFocus.request tid
    | none => rawFocus
  let pending' := match autoModalInput with
    | some tid => some tid
    | none => rt.pendingFocusTarget.filter (fun id => focus'.admits id && keepKitModal id)
  let vis' := if autoModalInput.isSome then false else rt.focusVisible
  let drag' := if traps' != rt.focus.traps then none
    else rt.activeScrollbarDrag.filter (fun d => focus'.admits d.regionId)
  let pressed' := if traps' != rt.focus.traps then none
    else rt.pressedEntity.filter focus'.admits
  if traps' != rt.focus.traps || focus'.owner != rt.focus.owner ||
      pending' != rt.pendingFocusTarget ||
      drag' != rt.activeScrollbarDrag || pressed' != rt.pressedEntity then
    { rt with
      focus := focus'
      focusVisible := vis'
      pendingFocusTarget := pending'
      activeScrollbarDrag := drag'
      pressedEntity := pressed'
      damage := Damage.add rt.damage rt.viewportDeviceRect }
  else rt

/-- Clear keyboard `:focus-visible` modality (e.g. on pointer interaction), damaging any previously
visible non-text focus ring so it disappears cleanly. -/
def clearFocusVisible (rt : RuntimeState σ) : RuntimeState σ :=
  if !rt.focusVisible then rt
  else
    let dmg' := match rt.focus.owner with
      | some old =>
        if isTextInputEntity old then rt.damage
        else Damage.add rt.damage (rt.entityDeviceRect old)
      | none => rt.damage
    { rt with focusVisible := false, damage := dmg' }

/-- Request focus for `entityId` with explicit `:focus-visible` modality and minimal border damage. -/
def requestFocusWithVisibility (rt : RuntimeState σ) (entityId : EntityId) (focusRect : Rect)
    (visible : Bool) : RuntimeState σ :=
  let wasOwner := rt.focus.owner == some entityId
  let focus' := rt.focus.request entityId
  let nowOwner := focus'.owner == some entityId
  let wasShown := wasOwner && (isTextInputEntity entityId || rt.focusVisible)
  let nowShown := nowOwner && (isTextInputEntity entityId || visible)
  let borderDmg := focusBorderDamage wasShown nowShown focusRect
  let dmg' := match borderDmg with
    | none => rt.damage
    | some r => Damage.add rt.damage r
  let dmg' :=
    match rt.focus.owner with
    | none => dmg'
    | some old =>
      if old != entityId && focus'.owner != rt.focus.owner && (isTextInputEntity old || rt.focusVisible) then
        Damage.add dmg' (rt.entityDeviceRect old)
      else if old != entityId && focus'.owner == rt.focus.owner && rt.focusVisible && !visible && !isTextInputEntity old then
        Damage.add dmg' (rt.entityDeviceRect old)
      else dmg'
  { rt with focus := focus', focusVisible := visible, damage := dmg' }

/-- Request focus for `entityId` via `FocusState.request` preserving current `focusVisible` modality
and accumulating `focusBorderDamage` over `focusRect` when visible focus changes. -/
def requestFocus (rt : RuntimeState σ) (entityId : EntityId) (focusRect : Rect) : RuntimeState σ :=
  rt.requestFocusWithVisibility entityId focusRect rt.focusVisible

/-- Apply one `Event` to the runtime state and invoke the application's event reducer `onEvent`. -/
def stepEvent (rt : RuntimeState σ) (onEvent : σ → Event → σ × Damage) (ev : Event) :
    RuntimeState σ :=
  let rt := match ev with
    | .pointerMove px py | .pointerButton px py _ _ =>
      { rt with lastPointerSub := some (px, py), hoverReconciledFor := none }
    | .pointerLeave => { rt with lastPointerSub := none, hoverReconciledFor := none }
    | .resize .. | .scale .. => { rt with hoverReconciledFor := none }
    | _ => rt
  -- Consume pointer press/move/release when interacting with an admitted overlay scrollbar so
  -- dragging never clicks, focuses, or activates underlying rows/widgets (nor escapes modal traps).
  match ev with
  | .pointerButton px py 0x110 true =>
    if let some (region, geom) := hitTestScrollbar rt.scrollRegions px py rt.focus.admits then
      let (nextOff, grabOffsetSub) := geom.pointerPress region.offsetY px py
      let drag : ScrollbarDragState :=
        { regionId := region.id, grabOffsetSub, lastPy := py, geom, lastDispatchedOffset := some nextOff }
      let rt0 := { rt.clearFocusVisible with pressedEntity := none, activeScrollbarDrag := some drag }
      let (app', appDmg) := onEvent rt0.app (.scrollTo region.id nextOff)
      let finalDmg := appDmg.elim rt0.damage (Damage.add rt0.damage)
      { rt0 with app := app', damage := finalDmg }
    else
      stepEventNormal rt onEvent ev
  | .pointerMove _px py =>
    if let some drag := rt.activeScrollbarDrag then
      if !rt.focus.admits drag.regionId then
        stepEventNormal { rt with activeScrollbarDrag := none } onEvent ev
      else if py == drag.lastPy then rt
      else
        let nextOff := drag.geom.offsetForThumbTop (py - drag.grabOffsetSub)
        let (app', appDmg) := onEvent rt.app (.scrollTo drag.regionId nextOff)
        let finalDmg := appDmg.elim rt.damage (Damage.add rt.damage)
        { rt with
          app := app'
          activeScrollbarDrag := some { drag with lastPy := py, lastDispatchedOffset := some nextOff }
          damage := finalDmg }
    else
      stepEventNormal rt onEvent ev
  | .pointerButton _px _py 0x110 false =>
    if rt.activeScrollbarDrag.isSome then
      { rt with activeScrollbarDrag := none, pressedEntity := none }
    else
      stepEventNormal rt onEvent ev
  | _ => stepEventNormal rt onEvent ev
where
  stepEventNormal (rt : RuntimeState σ) (onEvent : σ → Event → σ × Damage) (ev : Event) :
      RuntimeState σ :=
    let rt1 : RuntimeState σ :=
      match ev with
      | .resize w h =>
        let w1 := if w > 0 then w else rt.wayland.pendingW
        let h1 := if h > 0 then h else rt.wayland.pendingH
        let changed := w1 != rt.wayland.pendingW || h1 != rt.wayland.pendingH
        let wl' := { rt.wayland with pendingW := w1, pendingH := h1 }
        let (bw, bh) := wl'.deviceBufferSize
        { rt with
          wayland := wl'
          activeScrollbarDrag := none
          pressedEntity := if changed then none else rt.pressedEntity
          lastImeRect := if changed then none else rt.lastImeRect
          forceFullRepaint := true
          damage := Damage.add rt.damage { x := 0, y := 0, w := (bw : Int), h := (bh : Int) } }
      | .scale s120 =>
        let sc := if s120 > 0 then s120 else 120
        let changed := sc != rt.wayland.scale120
        let wl' := { rt.wayland with scale120 := sc }
        let (bw, bh) := wl'.deviceBufferSize
        { rt with
          wayland := wl'
          activeScrollbarDrag := none
          pressedEntity := if changed then none else rt.pressedEntity
          lastImeRect := if changed then none else rt.lastImeRect
          forceFullRepaint := true
          damage := Damage.add rt.damage { x := 0, y := 0, w := (bw : Int), h := (bh : Int) } }
      | .windowFocus f =>
        let dmg := focusBorderDamage rt.windowFocused f rt.viewportDeviceRect
        let d' := match dmg with | none => rt.damage | some r => Damage.add rt.damage r
        { rt with
          windowFocused := f
          activeScrollbarDrag := retainOnFocus f rt.activeScrollbarDrag
          pressedEntity := retainOnFocus f rt.pressedEntity
          damage := d' }
      | .pointerMove px py =>
        let hit := hitTest rt.hitRegions px py
        { rt with hoveredEntity := hit
                  damage := rt.damage.addHoverTransition rt.entityDeviceRect rt.hoveredEntity hit }
      | .pointerLeave =>
        { rt with hoveredEntity := none
                  activeScrollbarDrag := none
                  pressedEntity := none
                  damage := rt.damage.addHoverTransition rt.entityDeviceRect rt.hoveredEntity none }
      | .pointerButton px py button down =>
        if button != 0x110 then
          if down then rt.clearFocusVisible else rt
        else if down then
          match hitTest rt.hitRegions px py with
          | some id =>
            if !rt.focus.admits id then
              { rt.clearFocusVisible with pressedEntity := none }
            else
              let r := (rt.hitRegions.find? (·.1 == id)).map (·.2) |>.getD rt.viewportDeviceRect
              let devR := roundRectOut rt.wayland.scale120 r
              let focused := if rt.focusableOrder.contains id || rt.pendingFocusTarget == some id then
                  rt.requestFocusWithVisibility id devR false
                else rt.clearFocusVisible
              let pending' := rt.pendingFocusTarget.filter (fun t => focused.focus.owner == some t)
              { focused with pendingFocusTarget := pending', pressedEntity := some id }
          | none => rt.clearFocusVisible
        else
          match hitTest rt.hitRegions px py, rt.pressedEntity with
          | some id, some pressed =>
            let rt' := { rt with pressedEntity := none }
            if id == pressed && rt'.focus.admits id then
              let (app', appDmg) := onEvent rt'.app (.activate id)
              let finalDmg := match appDmg with
                | none => rt'.damage
                | some r => Damage.add rt'.damage r
              { rt' with app := app', damage := finalDmg }
            else rt'
          | _, _ => { rt with pressedEntity := none }
      | .scroll _px _py _dx dy =>
        if !rt.scrollRegions.isEmpty then rt else
        let (_, vhSub) := rt.wayland.logicalSubSize
        let nextOff := scrollStep rt.contentHeightSub vhSub rt.scrollOffsetSub dy
        if nextOff == rt.scrollOffsetSub then rt
        else { (rt.markFullDamage) with scrollOffsetSub := nextOff }
      | .closeRequested =>
        { rt with running := false, activeScrollbarDrag := none }
      | .key keysym mods state =>
        if state == .pressed || state == .repeated then
          let kmods := maskKeyMods mods
          -- Plain Tab / Shift+Tab share one focus traversal policy; Ctrl/Alt/Logo+Tab pass through to the app.
          if (keysym == 0xff09 || keysym == 0xfe20) && (kmods &&& 0xE) == 0 then
            let reverse := keysym == 0xfe20 || (kmods &&& 1) != 0
            let focus' := cycleFocusRuntime rt.focus (if reverse then rt.focusableOrder.reverse else rt.focusableOrder)
            let dmg' :=
              if focus'.owner == rt.focus.owner && rt.focusVisible then rt.damage
              else
                let d0 := match rt.focus.owner with
                  | some old =>
                    if isTextInputEntity old || rt.focusVisible then
                      Damage.add rt.damage (rt.entityDeviceRect old)
                    else rt.damage
                  | none => rt.damage
                match focus'.owner with
                | some nextId => Damage.add d0 (rt.entityDeviceRect nextId)
                | none => d0
            let pending' := rt.pendingFocusTarget.filter (fun t => focus'.owner == some t)
            { rt with focus := focus', focusVisible := true, pendingFocusTarget := pending', damage := dmg' }
          else if keysym == 0xff0d || keysym == 0xff8d || keysym == 0x20 then
            match rt.focus.owner with
            | some id =>
              if !rt.isFocusPresent id then rt
              else if keysym == 0x20 then
                -- Space inserts `" "` into focused text inputs or an active modal Kit text input (`910000` / `810098`).
                if isTextInputEntity id || rt.modalKitTextOwner.isSome then rt
                else if state == .repeated || kmods != 0 then rt
                else
                  let (app', appDmg) := onEvent rt.app (Event.activate id)
                  let finalDmg := match appDmg with
                    | none => rt.damage
                    | some r => Damage.add rt.damage r
                  { rt with app := app', damage := finalDmg }
              else if isKitModalTextInputEntity id then
                -- `CommandPalette` (`910000`) and `InlineRename` (`810098`) handle `Return` via raw `.key` without `.composerReturn`.
                rt
              else
                let editorReturn := isComposerReturnEntity id
                let modsAllowed := if editorReturn then (kmods &&& 0xE) == 0 else kmods == 0
                if state == .repeated || !modsAllowed then rt else
                let action := if editorReturn then
                    Event.composerReturn ((kmods &&& 1) != 0)
                  else Event.activate id
                let (app', appDmg) := onEvent rt.app action
                let finalDmg := match appDmg with
                  | none => rt.damage
                  | some r => Damage.add rt.damage r
                { rt with app := app', damage := finalDmg }
            | none => rt
          else rt
        else rt
      | _ => rt
    let prevTextOwner := rt.effectiveTextOwner
    let nextTextOwner := rt1.effectiveTextOwner
    let lostEditor := prevTextOwner.isSome &&
      (nextTextOwner != prevTextOwner || (rt.windowFocused && !rt1.windowFocused))
    let rt1 := if lostEditor then
        let (app, dmg) := onEvent rt1.app (.preedit "" 0 0)
        { rt1 with app, damage := dmg.elim rt1.damage (Damage.add rt1.damage) }
      else rt1
    let isText := match ev with
      | .text _ | .preedit .. | .imeBatch .. => true
      | _ => false
    -- Text and IME events go to `effectiveTextOwner` (focused native editor or active `LeanUI.Kit`
    -- modal text input `910000` / `810098`) or to `externalTextFocus` (`externalTextOwner`).
    if isText && nextTextOwner.isNone && rt1.lastImeOwner != some externalTextOwner then rt1 else
    let (app', appDmg) := onEvent rt1.app ev
    let finalDmg := match appDmg with
      | none => rt1.damage
      | some r => Damage.add rt1.damage r
    { rt1 with app := app', damage := finalDmg }

/-- Return the synthesized activation event (`.activate id` or `.composerReturn`) that
`stepEvent` dispatches for `ev`, or `ev` itself when no activation occurs. -/
def effectiveEvent (rt : RuntimeState σ) (ev : Event) : Event :=
  match ev with
  | .pointerButton px py 0x110 false =>
    if rt.activeScrollbarDrag.isSome then ev
    else match hitTest rt.hitRegions px py, rt.pressedEntity with
    | some id, some pressed => if id == pressed && rt.focus.admits id then .activate id else ev
    | _, _ => ev
  | .key keysym mods state =>
    let kmods := maskKeyMods mods
    if (state == .pressed || state == .repeated) &&
        (keysym == 0xff0d || keysym == 0xff8d || keysym == 0x20) then
      match rt.focus.owner with
      | some id =>
        if !rt.isFocusPresent id then ev
        else if keysym == 0x20 then
          if isTextInputEntity id || rt.modalKitTextOwner.isSome then ev
          else if state == .repeated || kmods != 0 then ev
          else .activate id
        else if isKitModalTextInputEntity id then ev
        else
          let editorReturn := isComposerReturnEntity id
          let modsAllowed := if editorReturn then (kmods &&& 0xE) == 0 else kmods == 0
          if state == .repeated || !modsAllowed then ev
          else if editorReturn then .composerReturn ((kmods &&& 1) != 0)
          else .activate id
      | none => ev
    else ev
  | _ => ev

/-- Apply one `Event` and reconcile focus via `focusChange`, passing the synthesized
`.activate` / `.composerReturn` event whenever `stepEvent` dispatched one. -/
def stepEventWithFocus (rt : RuntimeState σ) (onEvent : σ → Event → σ × Damage)
    (focusChange : σ → σ → Event → Option Nat) (ev : Event) : RuntimeState σ :=
  let before := rt.app
  let dispatched := rt.effectiveEvent ev
  let rt' := rt.stepEvent onEvent ev
  match focusChange before rt'.app dispatched with
  | some target => { rt'.requestFocus target rt'.viewportDeviceRect with pendingFocusTarget := some target }
  | none => rt'

end RuntimeState

/-- Coalesce adjacent `.scroll`, `.pinchUpdate`, and `.swipeUpdate` events in the same Wayland frame
(absorbing interleaved `.time` stamps emitted by `wl_pointer` / `zwp_pointer_gesture_*`) so high-rate
touchpad bursts update layout and repaint once per frame. `.scroll` only merges matching pointer
coordinates and same-sign axis deltas; `.pinchUpdate` sums `(dx, dy, rot)` while keeping the latest
cumulative `scaleFixed256` relative to `pinchBegin`. -/
def coalesceScrollEvents (evs : Array Event) : Array Event :=
  evs.foldl (init := #[]) fun acc ev =>
    match ev with
    | .scroll x2 y2 dx2 dy2 =>
      if dx2 == 0 && dy2 == 0 then acc
      else
        let canMerge (x1 y1 dx1 dy1 : Int) : Bool :=
          x1 == x2 && y1 == y2 && dx1 * dx2 ≥ 0 && dy1 * dy2 ≥ 0
        match acc.back? with
        | some (.scroll x1 y1 dx1 dy1) =>
          if canMerge x1 y1 dx1 dy1 then
            acc.pop.push (.scroll x1 y1 (dx1 + dx2) (dy1 + dy2))
          else acc.push ev
        | some (.time t) =>
          match acc[acc.size - 2]? with
          | some (.scroll x1 y1 dx1 dy1) =>
            if canMerge x1 y1 dx1 dy1 then
              let base := acc.pop.pop
              let base := match base.back? with | some (.time _) => base.pop | _ => base
              base.push (.time t) |>.push (.scroll x1 y1 (dx1 + dx2) (dy1 + dy2))
            else acc.push ev
          | _ => acc.push ev
        | _ => acc.push ev
    | .pinchUpdate x2 y2 dx2 dy2 scale2 rot2 =>
      match acc.back? with
      | some (.pinchUpdate x1 y1 dx1 dy1 _ rot1) =>
        if x1 == x2 && y1 == y2 then
          acc.pop.push (.pinchUpdate x1 y1 (dx1 + dx2) (dy1 + dy2) scale2 (rot1 + rot2))
        else acc.push ev
      | some (.time t) =>
        match acc[acc.size - 2]? with
        | some (.pinchUpdate x1 y1 dx1 dy1 _ rot1) =>
          if x1 == x2 && y1 == y2 then
            let base := acc.pop.pop
            let base := match base.back? with | some (.time _) => base.pop | _ => base
            base.push (.time t) |>.push (.pinchUpdate x1 y1 (dx1 + dx2) (dy1 + dy2) scale2 (rot1 + rot2))
          else acc.push ev
        | _ => acc.push ev
      | _ => acc.push ev
    | .swipeUpdate x2 y2 dx2 dy2 =>
      match acc.back? with
      | some (.swipeUpdate x1 y1 dx1 dy1) =>
        if x1 == x2 && y1 == y2 then
          acc.pop.push (.swipeUpdate x1 y1 (dx1 + dx2) (dy1 + dy2))
        else acc.push ev
      | some (.time t) =>
        match acc[acc.size - 2]? with
        | some (.swipeUpdate x1 y1 dx1 dy1) =>
          if x1 == x2 && y1 == y2 then
            let base := acc.pop.pop
            let base := match base.back? with | some (.time _) => base.pop | _ => base
            base.push (.time t) |>.push (.swipeUpdate x1 y1 (dx1 + dx2) (dy1 + dy2))
          else acc.push ev
        | _ => acc.push ev
      | _ => acc.push ev
    | _ => acc.push ev

/-- Whether an event originates from Wayland `zwp_text_input_v3` IME delivery. -/
def isImeEvent : Event → Bool
  | .imeBatch .. | .preedit .. => true
  | _ => false

/-- Apply one `pumpEvents` batch to `rt`, dropping trailing `.imeBatch`/`.preedit` events once
focus ownership or logical IME context changes within the frame (or changed during `pollFrame`
before `Wayland.syncTextFocus` cycled `disable`/`enable` and advanced `imeEnableSerial`). -/
def applyEventRuns {σ : Type} (rt : RuntimeState σ) (runs : Array Wayland.EventRun)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (focusChange : σ → σ → Event → Option Nat := fun _ _ _ => none)
    (focusTraps : σ → List (List EntityId) := fun _ => [])
    (imeSessionKey : σ → String := fun _ => "")
    (clearPreedit : σ → σ × Bool := fun s => (s, false)) : RuntimeState σ := Id.run do
  -- Reconcile active modal traps before reducing the first event (and even on empty batches, `Quorum Q6-1`).
  let mut st := rt.applyFocusTraps (focusTraps rt.app)
  let rtEffOwner := rt.effectiveTextOwner
  let stEffOwner := st.effectiveTextOwner
  let mut imeContextSwitched :=
    st.imeCyclePending ||
    (stEffOwner != rtEffOwner && stEffOwner.isSome) ||
    (st.lastImeOwner.isSome && st.lastImeOwner != some externalTextOwner &&
      (stEffOwner != st.lastImeOwner || imeSessionKey st.app != st.lastImeContext))
  let mut suppressActivatedSpaceText := false
  for run in runs do
    st := { st with wayland := { st.wayland with axisSource := run.source } }
    for ev in run.events do
      if imeContextSwitched && isImeEvent ev then
        continue
      if suppressActivatedSpaceText then
        suppressActivatedSpaceText := false
        if ev matches .text " " then
          continue
      let before := st.app
      let prevOwner := st.focus.owner
      let prevTextOwner := st.effectiveTextOwner
      let prevCtx := imeSessionKey before
      let dispatched := st.effectiveEvent ev
      let spaceActivated : Bool :=
        match ev, dispatched with
        | .key 0x20 _ .pressed, .activate _ => true
        | _, _ => false
      st := st.stepEvent (onEvent st) ev
      st := st.applyFocusTraps (focusTraps st.app)
      if let some target := focusChange before st.app dispatched then
        st := { st.requestFocus target st.viewportDeviceRect with pendingFocusTarget := some target }
      if spaceActivated then
        suppressActivatedSpaceText := true
      let nextTextOwner := st.effectiveTextOwner
      let switched := st.focus.owner != prevOwner || nextTextOwner != prevTextOwner || imeSessionKey st.app != prevCtx
      if switched then
        if nextTextOwner != prevTextOwner || imeSessionKey st.app != prevCtx then
          imeContextSwitched := true
          if st.lastImeOwner.isSome || prevTextOwner.isSome then
            st := { st with imeCyclePending := true }
        if prevTextOwner.isSome && (nextTextOwner != prevTextOwner || imeSessionKey st.app != prevCtx) then
          let (app', cleared) := clearPreedit st.app
          if cleared then
            st := { st with app := app', damage := Damage.add st.damage st.viewportDeviceRect }
          else if nextTextOwner != prevTextOwner then
            let (app'', dmg'') := onEvent st st.app (.preedit "" 0 0)
            st := { st with app := app'', damage := dmg''.elim st.damage (Damage.add st.damage) }
        else if st.focus.owner != prevOwner && prevOwner.any isTextInputEntity && nextTextOwner != prevTextOwner then
          let (app', cleared) := clearPreedit st.app
          if cleared then
            st := { st with app := app', damage := Damage.add st.damage st.viewportDeviceRect }
  return { st with wayland := { st.wayland with axisSource := rt.wayland.axisSource } }

/-- Dispatch a flat batch from a single source without coalescing. -/
def applyEventBatch {σ : Type} (rt : RuntimeState σ) (evs : Array Event)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (focusChange : σ → σ → Event → Option Nat := fun _ _ _ => none)
    (focusTraps : σ → List (List EntityId) := fun _ => [])
    (imeSessionKey : σ → String := fun _ => "")
    (clearPreedit : σ → σ × Bool := fun s => (s, false)) : RuntimeState σ :=
  applyEventRuns rt #[⟨rt.wayland.axisSource, evs⟩] onEvent focusChange focusTraps imeSessionKey clearPreedit

/-- Never merge across a source boundary, even for equal coordinates and signs. -/
def coalesceEventRuns (runs : Array Wayland.EventRun) : Array Wayland.EventRun :=
  runs.map fun run => { run with events := coalesceScrollEvents run.events }

theorem coalesceEventRuns_sources (runs : Array Wayland.EventRun) :
    (coalesceEventRuns runs).map (·.source) = runs.map (·.source) := by
  simp [coalesceEventRuns, Array.map_map, Function.comp_def]

/-- Pump Wayland events and reduce them. Returns the state and the nanos spent in the pump,
so `runWindow` can record `pump_us` after an input-first poll. -/
def pumpAndApplyEvents {σ : Type} (rt : RuntimeState σ)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (focusChange : σ → σ → Event → Option Nat := fun _ _ _ => none)
    (focusTraps : σ → List (List EntityId) := fun _ => [])
    (imeSessionKey : σ → String := fun _ => "")
    (clearPreedit : σ → σ × Bool := fun s => (s, false)) :
    IO (RuntimeState σ × Nat) := do
  let pumpStart ← FrameStats.start rt.frameStats
  let (wl1, runs) ← Wayland.pumpEventRuns rt.wayland
  let st := applyEventRuns { rt with wayland := wl1 } (coalesceEventRuns runs)
    onEvent focusChange focusTraps imeSessionKey clearPreedit
  let pumpEnd ← FrameStats.start rt.frameStats
  return (st, pumpEnd - pumpStart)

/-- Render a frame whose events have already been applied by `pumpAndApplyEvents`.
`pumpNs` is written into `FrameStats.pump` (zero when this function pumps nothing itself). -/
def renderPreparedFrameWithRegions {σ : Type} (rt : RuntimeState σ) (pumpNs : Nat)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (view : RuntimeState σ → IO (FrameView × List ScrollRegion))
    (clearPreedit : σ → σ × Bool := fun s => (s, false))
    (images : Option (σ → ImageStore) := none) :
    IO (RuntimeState σ) := do
  let mut st := rt
  if !needsRedraw st.damage then
    -- Quiescent: `cullSubtreeDamage` / empty damage means nothing to rasterize.
    return { st with quiescentSkips := st.quiescentSkips + 1, damage := none }
  if !st.wayland.headless && st.wayland.frameCallbackPending && !st.wayland.configurePendingCommit then
    return { st with frameCallbackSkips := st.frameCallbackSkips + 1 }
  let frameT0 ← IO.monoNanosNow
  let (bw, bh) := st.wayland.deviceBufferSize
  let vkBase := match images with
    | some f => { st.vulkan with images := f st.app }
    | none => st.vulkan
  let vk0 :=
    if vkBase.width != bw || vkBase.height != bh then
      { vkBase with
        width := bw
        height := bh
        framebuffer := ByteArray.empty }
    else vkBase
  let viewStart ← FrameStats.start st.frameStats
  let ((atlas', clearColor, scene, regions, focusOrder), scrollRegions) ← view { st with vulkan := vk0 }
  if let some ref := st.frameStats then
    let viewEnd ← IO.monoNanosNow
    let area := st.damage.elim 0 fun r => (r.w * r.h).toNat
    ref.modify fun s => { s with pump := pumpNs, damage := area, view := viewEnd - viewStart }
  let activeScrollbarDrag := reconcileScrollbarDrag st.activeScrollbarDrag scrollRegions st.focus.admits
  let prevHitRegions := st.hitRegions
  let prevFocusOwner := st.focus.owner
  let focusPub : FocusState :=
    { st.focus with owner := prevFocusOwner.filter (fun id => st.focus.admits id && focusOrder.contains id) }
  let pressedPub := st.pressedEntity.filter (fun id => focusPub.admits id && regions.any (·.1 == id))
  let nextHover := st.lastPointerSub.bind (fun (px, py) => hitTest regions px py)
  let pubRectFor (id : EntityId) : Rect :=
    match (regions.find? (·.1 == id)).orElse (fun _ => prevHitRegions.find? (·.1 == id)) with
    | some (_, r) => roundRectOut st.wayland.scale120 r
    | none => st.viewportDeviceRect
  let allowHoverRepaint :=
    nextHover != st.hoveredEntity && (st.lastPointerSub.isNone || st.hoverReconciledFor != st.lastPointerSub)
  let nextHoverReconciled :=
    if allowHoverRepaint then st.lastPointerSub else st.hoverReconciledFor
  let mut postPubDamage : Damage :=
    if allowHoverRepaint then Damage.addHoverTransition none pubRectFor st.hoveredEntity nextHover
    else none
  let mut appPub := st.app
  let mut imeCyclePub := st.imeCyclePending
  let prevEffOwner := st.effectiveTextOwner
  let nextEffOwner : Option EntityId :=
    match focusPub.owner.filter isTextInputEntity with
    | some id => some id
    | none =>
      match focusPub.traps with
      | inner :: _ => inner.find? (fun id => isKitModalTextInputEntity id && focusPub.admits id && focusOrder.contains id)
      | [] => none
  if focusPub.owner != prevFocusOwner || nextEffOwner != prevEffOwner then
    if st.lastImeOwner.isSome || prevEffOwner.isSome then
      imeCyclePub := true
    if prevEffOwner.isSome && nextEffOwner != prevEffOwner then
      let (appCleared, cleared) := clearPreedit appPub
      if cleared then
        appPub := appCleared
        postPubDamage := Damage.add postPubDamage st.viewportDeviceRect
      else
        let (appPre, dmgPre) := onEvent st appPub (.preedit "" 0 0)
        appPub := appPre
        postPubDamage := dmgPre.elim postPubDamage (Damage.add postPubDamage)
  -- Transfer the old surface into the painter; retaining it in `st` forces
  -- a framebuffer-sized copy even for a small in-place repaint.
  st := { st with vulkan := default }
  if (!st.wayland.headless || st.cocoa.window != 0) && vk0.backend != .cpuShm then
    let wlRef ← IO.mkRef st.wayland
    -- A Cocoa window has no compositor frame callbacks: MoltenVK paces the Metal layer itself.
    let prePresent : IO Unit := if st.cocoa.window != 0 then pure () else do
      let wlA ← Wayland.syncViewportDestination (← wlRef.get)
      let wlB ← Wayland.requestFrameCallback wlA
      wlRef.set wlB
    let onAborted : IO Unit := if st.cocoa.window != 0 then pure () else do
      let wlC ← Wayland.cancelFrameCallback (← wlRef.get)
      wlRef.set wlC
    let (vkGpu, atlasGpu, handledByVk, didPresent) ←
      Vulkan.renderAndPresentGpu vk0 clearColor atlas' scene st.damage prePresent onAborted st.forceFullRepaint st.frameStats
    let wlAfter ← wlRef.get
    if handledByVk then
      let frameT1 ← IO.monoNanosNow
      if didPresent then
        return {
          st with
          app := appPub
          wayland := wlAfter
          vulkan := vkGpu
          atlas := atlasGpu
          focus := focusPub
          imeCyclePending := imeCyclePub
          hoveredEntity := nextHover
          hoverReconciledFor := nextHoverReconciled
          pressedEntity := pressedPub
          hitRegions := regions
          scrollRegions
          activeScrollbarDrag
          focusableOrder := focusOrder
          pendingFocusTarget := none
          damage := postPubDamage
          forceFullRepaint := false
          framesRendered := st.framesRendered + 1
          presentCount := st.presentCount + 1
          lastFrameTotalNs := (frameT1 - frameT0).toUInt64
        }
      else
        -- Swapchain recreation / zero-extent suspension: the user still sees the previous frame,
        -- so retain the previously displayed interaction geometry until presentation succeeds (`Quorum Q6-2`).
        let retainedDamage :=
          if bw > 0 && bh > 0 then some ⟨0, 0, bw, bh⟩ else st.damage
        return {
          st with
          wayland := wlAfter
          vulkan := vkGpu
          atlas := atlasGpu
          damage := retainedDamage
          lastFrameTotalNs := (frameT1 - frameT0).toUInt64
        }
    -- Runtime DEVICE_LOST fallback: render CPU frame so `runWindow` presents via `wl_shm`.
    let vkCpu ← Vulkan.renderFrame vkGpu clearColor atlasGpu scene
    let frameT1 ← IO.monoNanosNow
    return {
      st with
      app := appPub
      wayland := wlAfter
      vulkan := vkCpu
      atlas := atlasGpu
      focus := focusPub
      imeCyclePending := imeCyclePub
      hoveredEntity := nextHover
      hoverReconciledFor := nextHoverReconciled
      pressedEntity := pressedPub
      hitRegions := regions
      scrollRegions
      activeScrollbarDrag
      focusableOrder := focusOrder
      pendingFocusTarget := none
      damage := postPubDamage
      forceFullRepaint := false
      framesRendered := st.framesRendered + 1
      lastFrameTotalNs := (frameT1 - frameT0).toUInt64
    }
  let vk' ← match st.damage with
    | some dirty => Vulkan.renderFrameDamage vk0 clearColor atlas' dirty scene st.forceFullRepaint
    | none => Vulkan.renderFrame vk0 clearColor atlas' scene
  let frameT1 ← IO.monoNanosNow
  return {
    st with
    app := appPub
    vulkan := vk'
    atlas := atlas'
    focus := focusPub
    imeCyclePending := imeCyclePub
    hoveredEntity := nextHover
    hoverReconciledFor := nextHoverReconciled
    pressedEntity := pressedPub
    hitRegions := regions
    scrollRegions
    activeScrollbarDrag
    focusableOrder := focusOrder
    pendingFocusTarget := none
    damage := postPubDamage
    forceFullRepaint := false
    framesRendered := st.framesRendered + 1
    lastFrameTotalNs := (frameT1 - frameT0).toUInt64
  }

/-- Execute one frame tick:
1. Pump Wayland events (`Wayland.pumpEvents`) and reduce them through `stepEvent`.
2. Check `needsRedraw rt.damage`: if `false`, skip rendering completely (`quiescentSkips + 1`).
3. If `needsRedraw rt.damage == true`, build the `Scene`, render via `Vulkan.renderFrame`, and
   clear `rt.damage` to `none`. -/
def stepFrameWithRegions {σ : Type} (rt : RuntimeState σ)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (view : RuntimeState σ → IO (FrameView × List ScrollRegion))
    (focusChange : σ → σ → Event → Option Nat := fun _ _ _ => none)
    (focusTraps : σ → List (List EntityId) := fun _ => [])
    (imeSessionKey : σ → String := fun _ => "")
    (clearPreedit : σ → σ × Bool := fun s => (s, false))
    (images : Option (σ → ImageStore) := none) :
    IO (RuntimeState σ) := do
  let (pumped, pumpNs) ← pumpAndApplyEvents rt onEvent focusChange focusTraps imeSessionKey clearPreedit
  renderPreparedFrameWithRegions pumped pumpNs onEvent view clearPreedit images

/-- Frame tick for views without independently scrollable input regions.
    Preserves any modal `rt.focus.traps` pre-populated on `rt` when no explicit `focusTraps`
    callback is supplied (e.g. `LeanUIDemo` modal golden & quiescence benchmarks). -/
def stepFrame {σ : Type} (rt : RuntimeState σ) (onEvent : σ → Event → σ × Damage)
    (view : RuntimeState σ → IO FrameView)
    (focusTraps : σ → List (List EntityId) := fun _ => rt.focus.traps) : IO (RuntimeState σ) :=
  stepFrameWithRegions rt (fun _ => onEvent) (fun st => do return (← view st, []))
    (focusTraps := focusTraps)

/-- Build the canonical Orb Desktop canary scene. -/
def buildCanaryScene (rt : RuntimeState Unit) :
    IO (Text.GlyphAtlasCache × Color × Scene × List (EntityId × Rect) × List EntityId) := do
  let (bw, bh) := rt.wayland.deviceBufferSize
  let sc := rt.wayland.scale120
  let px (n : Int) : Int := (n * (sc : Int)) / (scaleDen : Int)
  let pxNat (n : Nat) : Nat := (n * sc) / scaleDen

  let bgClear : Color := 0x0D1117FF
  let sidebarBg : Color := 0x161B22FF
  let headerBg : Color := 0x161B22FF
  let cardBg : Color := 0x1F242DFF
  let codeBg : Color := 0x090D13FF
  let borderCol : Color := 0x30363DFF
  let accentCol : Color := 0x58A6FFFF
  let textPrimary : Color := 0xE6EDF3FF
  let textMuted : Color := 0x8B949EFF

  let sidebarW := px 260
  let headerH := px 48
  let pad := px 20
  let cardW := max 120 ((bw : Int) - sidebarW - 2 * pad)

  let mut prims : Scene := #[]
  -- 1. Left navigation sidebar + 1px right border
  let sidebarRect : Rect := { x := 0, y := 0, w := sidebarW, h := (bh : Int) }
  prims := prims.push (.rrect sidebarRect sidebarBg (0, 0, 0, 0) (0, max 1 (pxNat 1), 0, 0) borderCol)

  -- 2. Active mission pill in sidebar
  let pillRect : Rect := { x := px 12, y := px 60, w := sidebarW - px 24, h := px 36 }
  prims := prims.push (.quad pillRect 0x1F6FEB33 (pxNat 8) (max 1 (pxNat 1)) accentCol)

  -- 3. Top header bar
  let headerRect : Rect := { x := sidebarW, y := 0, w := (bw : Int) - sidebarW, h := headerH }
  prims := prims.push (.rrect headerRect headerBg (0, 0, 0, 0) (0, 0, max 1 (pxNat 1), 0) borderCol)

  -- 4. Transcript card with SDF drop shadow + rounded border
  let cardRect : Rect := { x := sidebarW + pad, y := headerH + pad, w := cardW, h := px 220 }
  prims := prims.push (.shadow cardRect 0x00000066 (pxNat 10) (max 2 (pxNat 6)))
  prims := prims.push (.quad cardRect cardBg (pxNat 10) (max 1 (pxNat 1)) borderCol)

  -- 5. Code block container inside transcript card
  let codeRect : Rect :=
    { x := cardRect.x + px 16
      y := cardRect.y + px 64
      w := max 60 (cardRect.w - px 32)
      h := px 120 }
  prims := prims.push (.quad codeRect codeBg (pxNat 6) (max 1 (pxNat 1)) borderCol)

  -- 6. Bottom composer input box with kernel `focusBorder`
  let compRect : Rect :=
    { x := sidebarW + pad
      y := max (cardRect.bottom + pad) ((bh : Int) - px 84)
      w := cardW
      h := px 56 }
  prims := prims.push (.quad compRect cardBg (pxNat 10) (max 1 (pxNat 1)) borderCol)
  let focused := rt.focus.owner == some 1
  prims := prims.push (focusBorder focused compRect accentCol)

  -- 7. Shape & rasterize UI text runs into the shelf-packed glyph atlas if a font face is open
  let mut ac := rt.atlas
  if rt.primaryFont.facePtr != 0 then
    let (ac1, _, titleGlyphs) ←
      Text.layoutTextRun ac rt.primaryFont (15 * subPerPx) sc
        ((sidebarW + pad) * (subPerPx : Int) * (scaleDen : Int) / (sc : Int))
        ((px 30) * (subPerPx : Int) * (scaleDen : Int) / (sc : Int))
        textPrimary "LeanUI Wayland + Vulkan 1.3 Native Runtime"
    let (ac2, _, codeGlyphs) ←
      Text.layoutTextRun ac1 rt.primaryFont (13 * subPerPx) sc
        ((codeRect.x + px 14) * (subPerPx : Int) * (scaleDen : Int) / (sc : Int))
        ((codeRect.y + px 32) * (subPerPx : Int) * (scaleDen : Int) / (sc : Int))
        textMuted "theorem needsRedraw_none : needsRedraw none = false := rfl"
    ac := ac2
    prims := prims ++ titleGlyphs ++ codeGlyphs

  let subScale (v : Int) : Int := (v * (subPerPx : Int) * (scaleDen : Int)) / (max 1 (sc : Int))
  let compSubRect : Rect :=
    { x := subScale compRect.x, y := subScale compRect.y
      w := subScale compRect.w, h := subScale compRect.h }
  return (ac, bgClear, prims, [(1, compSubRect)], [1])

initialize runtimeSessionCounter : IO.Ref UInt64 ← IO.mkRef 1

/-- `RuntimeState` for the Wayland session `wl`, with the whole viewport damaged. -/
def initRuntimeOn {σ : Type} (cfg : RuntimeConfig) (wl : Wayland.WaylandClient) (initialApp : σ)
    (metalLayer : USize := 0) : IO (RuntimeState σ) := do
  let sid ← runtimeSessionCounter.modifyGet fun n => (n, n + 1)
  let (bw, bh) := wl.deviceBufferSize
  let useCpuOnly := (wl.headless && metalLayer == 0) || cfg.headless || cfg.headlessGolden.isSome
  let vk ←
    if useCpuOnly then Vulkan.initVulkan bw bh
    else Vulkan.initVulkanSurface bw bh wl.display wl.window.surface cfg.gpuMode wl.hasLinuxDmabuf metalLayer
  let primaryPat := if cfg.headlessGolden.isSome then "Inter" else cfg.fontPattern
  let monoPat := if cfg.headlessGolden.isSome then "DejaVu Sans Mono"
    else "Lilex Nerd Font,Lilex,IBM Plex Mono,DejaVu Sans Mono,monospace"
  let font ← Text.openFont 1 primaryPat
  let mono ← Text.openFont 2 monoPat
  let bold ← Text.openFont 3 s!"{primaryPat}:weight=bold"
  let medium ← Text.openFont 4 s!"{primaryPat}:weight=medium"
  let semibold ← Text.openFont 5 s!"{primaryPat}:weight=demibold"
  let focus0 : FocusState := { owner := some 1, traps := [] }
  let initDmg : Damage := some { x := 0, y := 0, w := (bw : Int), h := (bh : Int) }
  return {
    app := initialApp
    wayland := wl
    vulkan := vk
    atlas := { pageWidth := 1024, pageHeight := 1024, pad := 1 }
    primaryFont := font
    monoFont := mono
    boldFont := bold
    mediumFont := medium
    semiboldFont := semibold
    focus := focus0
    pendingFocusTarget := some 1
    windowFocused := true
    damage := initDmg
    sessionId := sid
  }

/-- Initialize `RuntimeState` from `RuntimeConfig`. -/
def initRuntime {σ : Type} (cfg : RuntimeConfig) (initialApp : σ) : IO (RuntimeState σ) := do
  let wl ← Wayland.connectOrHeadless (cfg.headless || cfg.headlessGolden.isSome) cfg.width cfg.height cfg.scale120
  initRuntimeOn cfg wl initialApp

/-- Open the application window. Fails when no Wayland compositor can show it. -/
def openWindowRuntime {σ : Type} (cfg : RuntimeConfig) (appId : String) (initialApp : σ) :
    IO (RuntimeState σ) := do
  if System.Platform.isOSX then
    let win ← FFI.cocoaOpen cfg.title cfg.width.toUInt32 cfg.height.toUInt32
    let (cw, _) := Cocoa.translate { window := win, widthPt := cfg.width, heightPt := cfg.height }
      (← FFI.cocoaPump win 0) 1
    let wl ← Wayland.connectOrHeadless true cw.widthPt cw.heightPt cw.scale120
    -- GPU: Vulkan (MoltenVK) on a CAMetalLayer; on any failure the CPU frames go to a plain layer.
    let metal ← try FFI.cocoaSetLayer win true catch _ => pure 0
    let rt ← initRuntimeOn cfg { wl with configured := true } initialApp metal
    if metal != 0 && rt.vulkan.backend == .cpuShm then
      discard <| FFI.cocoaSetLayer win false
    if (← IO.getEnv "LEANUI_LOG_BACKEND").isSome then
      IO.eprintln s!"lean-ui: backend {repr rt.vulkan.backend} device {rt.vulkan.icdName} {rt.vulkan.fallbackReason.getD ""}"
    return { rt with cocoa := cw }
  let wl ← Wayland.openWindow cfg.title appId cfg.width cfg.height cfg.scale120
  initRuntimeOn cfg wl initialApp

private def callArgs (a b c : UInt64) :=
  [a,b,c,0,0,0].foldl Wayland.pushU64LE ByteArray.empty

/-- A notification remains readable if the reader publishes before the window enters poll.
The caller joins its reader inside this scope, before the descriptor can be reused. -/
def withProducerWake {α : Type} (k : UInt32 → IO Unit → IO α) : IO α := do
  let create ← FFI.dlSym "" "eventfd"
  let signal ← FFI.dlSym "" "eventfd_write"
  let closeFd ← FFI.dlSym "" "close"
  if create == 0 || signal == 0 || closeFd == 0 then throw (IO.userError "window eventfd unavailable")
  -- Linux EFD_CLOEXEC | EFD_NONBLOCK, so children cannot inherit the descriptor.
  let fd := (← FFI.call create (callArgs 0 0x80800 0)).toUInt32
  if fd == 0xffffffff then throw (IO.userError "window eventfd allocation failed")
  try k fd (discard <| FFI.call signal (callArgs fd.toUInt64 1 0))
  finally discard <| FFI.call closeFd (callArgs fd.toUInt64 0 0)

/-- On Linux, poll the compositor fd with a timeout only when the app has a
background producer. Wayland input wakes immediately; the timeout samples the
mailbox without a frame-rate idle timer. `pumpEvents` owns actual dispatch. -/
private def withWindowWait {α σ : Type} (rt : RuntimeState σ) (wakeFd : Option UInt32)
    (k : (UInt64 → IO Unit) → IO α) (extraFd : Option UInt32 := none) : IO α := do
  if rt.wayland.display == 0 then return ← k (fun _ => IO.sleep 500)
  let getFd ← FFI.dlSym "libwayland-client.so.0" "wl_display_get_fd"
  let pollFn ← FFI.dlSym "" "poll"
  let flush ← FFI.dlSym "libwayland-client.so.0" "wl_display_flush"
  if getFd == 0 || pollFn == 0 || flush == 0 then throw (IO.userError "window poll unavailable")
  let fd ← FFI.call getFd (callArgs rt.wayland.display.toUInt64 0 0)
  let drain ← FFI.dlSym "" "eventfd_read"
  if wakeFd.isSome && drain == 0 then throw (IO.userError "window eventfd read unavailable")
  -- Up to three `struct pollfd { int fd; short events; short revents; }` (POLLIN = 1) at p, then
  -- the 8-byte eventfd counter at p + 24: the compositor, the producer wake, and `extraFd`, a
  -- descriptor the app reads itself (a web view host's socket), polled but never drained here.
  let p ← FFI.memAlloc 32
  if p == 0 then throw (IO.userError "window poll allocation failed")
  try
    let pollfd (f : UInt32) := Wayland.pushU32LE (Wayland.pushU32LE ByteArray.empty f) 1
    let fds : List UInt32 := wakeFd.toList ++ extraFd.toList
    for (f, i) in fds.zipIdx do FFI.memWrite (p + 8 * (i + 1).toUSize) (pollfd f)
    let count := (1 + fds.length).toUInt64
    let wait := fun timeout => do
      -- Dispatch can queue seat and IME requests after the event pump flushed.
      -- Wake on writability as well if the outgoing socket was full.
      let result ← FFI.call flush (callArgs rt.wayland.display.toUInt64 0 0)
      let events := if result.toUInt32 == 0xffffffff then 5 else 1
      FFI.memWrite p (Wayland.pushU32LE (Wayland.pushU32LE ByteArray.empty fd.toUInt32) events)
      discard <| FFI.call pollFn (callArgs p.toUInt64 count timeout)
    match wakeFd with
    | none => k (fun ms => wait (if extraFd.isSome then ms else min 500 ms))
    | some wake =>
      k (fun ms => do
        wait ms
        -- Nonblocking read coalesces notices. A compositor-only wake returns EAGAIN.
        discard <| FFI.call drain (callArgs wake.toUInt64 (p + 24).toUInt64 0))
  finally FFI.memFree p

-- POSIX clock() measures process CPU across all threads in microseconds on Linux.
-- Resolve once per enabled window. The existing native call bridge takes six slots.
private def initCpuClock : IO (IO (Option Nat)) := do
  let fn ← FFI.dlSym "" "clock"
  if fn == 0 then return pure none
  let args := callArgs 0 0 0
  return do
    let us ← FFI.call fn args
    return if us.toInt64 < 0 then none else some us.toNat

/-- macOS counterpart of `runWindow`: pump AppKit events (blocking only when nothing is due),
apply them, poll the app, render on the CPU and show the frame in the window. -/
def runWindowCocoa {σ : Type} (rt0 : RuntimeState σ)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (view : RuntimeState σ → IO (FrameView × List ScrollRegion))
    (pollFrame : RuntimeState σ → IO (σ × Damage)) (hasProducer : σ → Bool)
    (focusChange : σ → σ → Event → Option Nat) (workPending : σ → Bool)
    (animationVisible : RuntimeState σ → Bool) (focusTraps : σ → List (List EntityId))
    (imeSessionKey : σ → String) (clearPreedit : σ → σ × Bool) (images : σ → ImageStore)
    (takeWindowMove : σ → Option σ) (animationPeriodMs : RuntimeState σ → Nat) :
    IO (RuntimeState σ) := do
  let mut rt := rt0
  while rt.running do
    let timeout : UInt32 :=
      if needsRedraw rt.damage || workPending rt.app then 0
      else if animationVisible rt then (max 1 (animationPeriodMs rt)).toUInt32
      else if hasProducer rt.app then 16
      else 0xffffffff
    let (cw, runs) := Cocoa.translate rt.cocoa (← FFI.cocoaPump rt.cocoa.window timeout) rt.wayland.axisSource
    rt := applyEventRuns { rt with cocoa := cw } (coalesceEventRuns runs)
      onEvent focusChange focusTraps imeSessionKey clearPreedit
    if let some last := runs.back? then
      rt := { rt with wayland := { rt.wayland with axisSource := last.source } }
    let before := rt.app
    let (app, damage) ← pollFrame rt
    let app := (takeWindowMove app).getD app
    rt := ({ rt with app }).applyFocusTraps (focusTraps app)
    if let some rect := damage then rt := rt.markDirty rect
    if let some target := focusChange before app (.time 0) then
      rt := { rt.requestFocus target rt.viewportDeviceRect with pendingFocusTarget := some target }
    rt := { rt with vulkan := { rt.vulkan with images := images rt.app } }
    let rendered := rt.framesRendered
    rt ← renderPreparedFrameWithRegions rt 0 onEvent view clearPreedit (some images)
    let (bw, bh) := rt.wayland.deviceBufferSize
    if rt.framesRendered != rendered && rt.vulkan.backend == .cpuShm && rt.vulkan.framebuffer.size == bw * bh * 4 then
      FFI.cocoaPresent rt.cocoa.window rt.vulkan.framebuffer bw.toUInt32 bh.toUInt32
      rt := { rt with presentCount := rt.presentCount + 1 }
  return rt

/-- Run the window until it is closed: render and present when there is damage, otherwise
block on the compositor. Nothing is drawn before the first `xdg_surface.configure`. -/
def runWindow {σ : Type} (rt0 : RuntimeState σ)
    (onEvent : RuntimeState σ → σ → Event → σ × Damage)
    (view : RuntimeState σ → IO (FrameView × List ScrollRegion))
    (pollFrame : RuntimeState σ → IO (σ × Damage) := fun rt => pure (rt.app, none))
    (hasProducer : σ → Bool := fun _ => false)
    (focusChange : σ → σ → Event → Option Nat := fun _ _ _ => none)
    (wakeFd : Option UInt32 := none) (workPending : σ → Bool := fun _ => false)
    (animationVisible : RuntimeState σ → Bool := fun _ => false)
    (focusTraps : σ → List (List EntityId) := fun _ => [])
    (imeSessionKey : σ → String := fun _ => "")
    (clearPreedit : σ → σ × Bool := fun s => (s, false))
    (images : σ → ImageStore := fun _ => #[]) (extraFd : Option UInt32 := none)
    (cursorShape : RuntimeState σ → Option UInt32 := fun _ => none)
    (externalTextFocus : σ → Option Rect := fun _ => none)
    (takeWindowMove : σ → Option σ := fun _ => none)
    (animationPeriodMs : RuntimeState σ → Nat := fun _ => 16) :
    IO (RuntimeState σ) :=
  if rt0.cocoa.window != 0 then
    runWindowCocoa rt0 onEvent view pollFrame hasProducer focusChange workPending animationVisible
      focusTraps imeSessionKey clearPreedit images takeWindowMove animationPeriodMs
  else withWindowWait rt0 wakeFd (extraFd := extraFd) fun timedWait => do
  let log ← FrameStats.openLog initCpuClock
  let probe := log.map (·.sample)
  let mut rt := { rt0 with frameStats := probe }
  while rt.running do
    if !rt.wayland.configured then
      Wayland.waitEvents rt.wayland
      let (wl, runs) ← Wayland.pumpEventRuns rt.wayland
      rt := { rt with wayland := wl }
      for run in runs do
        rt := { rt with wayland := { rt.wayland with axisSource := run.source } }
        for ev in run.events do
          rt := rt.stepEvent (onEvent rt) ev
      rt := { rt with wayland := { rt.wayland with axisSource := wl.axisSource } }
    else
      if let some ref := probe then ref.set {}
      -- Input first: key, text and pointer events are reduced before the app is polled, so a
      -- focused field receives them on this wakeup instead of one frame later.
      if rt.windowFocused && rt.lastImeOwner.isNone && (externalTextFocus rt.app).isSome then
        rt := { rt with lastImeOwner := some externalTextOwner, lastImeContext := imeSessionKey rt.app }
      let (pumped, pumpNs) ← pumpAndApplyEvents rt onEvent focusChange focusTraps imeSessionKey clearPreedit
      rt := pumped
      let before := rt.app
      let pollT0 ← FrameStats.start probe
      let (app, damage) ← pollFrame rt
      let pollEnd ← FrameStats.start probe
      -- The app asked to move the window (a drag on its own title area): the compositor takes over.
      let app ← match takeWindowMove app with
        | some app' => Wayland.beginMove rt.wayland; pure app'
        | none => pure app
      rt := ({ rt with app }).applyFocusTraps (focusTraps app)
      if let some rect := damage then rt := rt.markDirty rect
      if let some target := focusChange before app (.time 0) then
        rt := { rt.requestFocus target rt.viewportDeviceRect with pendingFocusTarget := some target }
      let rendered := rt.framesRendered
      -- Promote again when `pollFrame` itself just discovered a focused field.
      if rt.windowFocused && rt.lastImeOwner.isNone && (externalTextFocus rt.app).isSome then
        rt := { rt with lastImeOwner := some externalTextOwner, lastImeContext := imeSessionKey rt.app }
      -- Textures for `Prim.image` (a web view's latest frame), read by every render path.
      rt := { rt with vulkan := { rt.vulkan with images := images rt.app } }
      rt ← renderPreparedFrameWithRegions rt pumpNs onEvent view clearPreedit (some images)
      if let some out := log then
        if rt.framesRendered != rendered && rt.vulkan.backend != .cpuShm then
          out.write (pollEnd - pollT0) rt.lastFrameTotalNs.toNat
      -- `cursor-shape-v1` shape: the app's choice when it has one (a web view's CSS cursor).
      let shape : UInt32 := if let some s := cursorShape rt then s else
        if rt.activeScrollbarDrag.isSome then 1
        else match rt.hoveredEntity with
          | some id =>
            if isTextInputEntity id && rt.focusableOrder.contains id then 9  -- text cursor in editable fields
            else if rt.focusableOrder.contains id then 4 else 1
          | none => 1
      let wl ← Wayland.syncCursor rt.wayland shape
      -- An editable element the app draws itself (a web view's focused field) also owns text input.
      let external := externalTextFocus rt.app
      let textOwner : Option EntityId :=
        if !rt.windowFocused then none
        else if external.isSome then some externalTextOwner
        else rt.effectiveTextOwner
      let imeCtx := imeSessionKey rt.app
      let imeWillDisableOrCycle :=
        rt.lastImeOwner.isSome && (rt.imeCyclePending || textOwner != rt.lastImeOwner || imeCtx != rt.lastImeContext)
      if imeWillDisableOrCycle then
        let (appCleared, cleared) := clearPreedit rt.app
        if cleared then
          rt := ({ rt with app := appCleared }).markDirty rt.viewportDeviceRect
      let wl ← if textOwner.isSome && rt.lastImeOwner.isSome &&
          (rt.imeCyclePending || textOwner != rt.lastImeOwner || imeCtx != rt.lastImeContext) then
          Wayland.syncTextFocus wl false
        else pure wl
      let wasImeEnabled := wl.imeEnabled
      let wl ← Wayland.syncTextFocus wl textOwner.isSome
      let caret := resolveImeCaretRect externalTextOwner textOwner external rt.hitRegions
      let wl ← match caret with
        -- Also after a cycle or late `zwp_text_input_v3.enter`: disable/enable reset the rectangle.
        | some r => if (!wasImeEnabled && wl.imeEnabled) || caret != rt.lastImeRect || textOwner != rt.lastImeOwner || imeCtx != rt.lastImeContext then
            Wayland.setTextCursorRect wl r else pure wl
        | none => pure wl
      rt := { rt with wayland := wl, lastImeOwner := textOwner, lastImeContext := imeCtx, imeCyclePending := false,
                      lastImeRect := caret }
      if rt.framesRendered != rendered && rt.vulkan.backend == .cpuShm then
        let presentDirty : Option Rect :=
          if rt.vulkan.lastDamagePixels == 0 then some ⟨0, 0, 0, 0⟩
          else rt.vulkan.lastUploadedDirtyRect
        let wl ← Wayland.present rt.wayland rt.vulkan.framebuffer presentDirty
        if let some out := log then
          let endNs ← IO.monoNanosNow
          out.sample.modify fun s => { s with endNs, record := none, present := none }
          out.write (pollEnd - pollT0) rt.lastFrameTotalNs.toNat
        rt := { rt with wayland := wl, presentCount := rt.presentCount + 1 }
      else if rt.running then
        -- Anti-busy-spin rule: when redraw is deferred awaiting `wl_callback.done`, block on
        -- Wayland fd + `wakeFd` even when `workPending rt.app == true`!
        let deferredByFrameCb := rt.wayland.frameCallbackPending && !rt.wayland.configurePendingCommit
        let period := max 1 (animationPeriodMs rt)
        let animWaitMs : IO UInt64 := do
          let rem := period - (← IO.monoMsNow) % period
          return (if rem == 0 then period else rem).toUInt64
        let repeatWaitMs : Option UInt64 ← match rt.wayland.repeatKey with
          | some rk =>
            if rt.wayland.repeatRate > 0 && rt.windowFocused then
              let now ← IO.monoMsNow
              pure (some (if now ≥ rk.nextMs then 0 else (rk.nextMs - now).toUInt64))
            else pure none
          | none => pure none
        let waitCapped (baseMs : UInt64) : IO Unit :=
          match repeatWaitMs with
          | some 0 => pure ()
          | some rw => timedWait (min baseMs rw)
          | none => timedWait baseMs
        -- A deferred frame resumes on `wl_callback.done`, so an animation needs no timer here:
        -- an occluded window (no frame callbacks) must not wake 60 times a second.
        -- Pending input (`workPending`, drained in one `pollFrame` turn) must be forwarded
        -- immediately rather than stalled behind the next vblank `wl_callback.done`.
        if workPending rt.app || repeatWaitMs == some 0 then pure ()
        else if deferredByFrameCb then waitCapped 0xffffffff
        else if animationVisible rt then waitCapped (← animWaitMs)
        else if hasProducer rt.app || repeatWaitMs.isSome then waitCapped 0xffffffff else Wayland.waitEvents rt.wayland
  return { rt with frameStats := none }

/-- Cleanly release font and Vulkan scratch resources owned by `RuntimeState`. -/
def shutdownRuntime {σ : Type} (rt : RuntimeState σ) : IO Unit := do
  if rt.wayland.xkbState != 0 then
    FFI.xkbFree rt.wayland.xkbState
  for face in rt.atlas.fallbackFonts do Text.closeFont face
  Text.closeFont rt.primaryFont
  Text.closeFont rt.monoFont
  Text.closeFont rt.boldFont
  Text.closeFont rt.mediumFont
  Text.closeFont rt.semiboldFont
  Vulkan.shutdownVulkan rt.vulkan
  if rt.cocoa.window != 0 then FFI.cocoaClose rt.cocoa.window
  Wayland.closeWindow rt.wayland

/-- Run the canonical Orb Desktop runtime or `--headless-golden <output.png>` verification pass. -/
def runMain (args : List String) : IO UInt32 := do
  let cfg := parseRuntimeArgs args
  let rt0 ← initRuntime cfg ()
  let onEv : Unit → Event → Unit × Damage := fun (_ : Unit) (_ : Event) => ((), none)
  let mut rt ← stepFrame rt0 onEv buildCanaryScene
  let extraFrames := if cfg.maxFrames > 1 then cfg.maxFrames - 1 else 1
  for _ in [0:extraFrames] do
    if rt.running then
      rt ← stepFrame rt onEv buildCanaryScene
  if let some outPath := cfg.headlessGolden then
    if let some parent := outPath.parent then
      IO.FS.createDirAll parent
    Vulkan.writeFramebufferPNG rt.vulkan outPath
  shutdownRuntime rt
  return 0

/-- Alias for `runMain` accepting CLI argument lists. -/
abbrev main (args : List String) : IO UInt32 := runMain args

end LeanUI.Runtime
