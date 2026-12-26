import LeanUI.Defs
import LeanUI.FFI
import LeanUI.Wayland

/-!
# LeanUI.Cocoa — macOS window backend: raw `NSEvent` records to LeanUI `Event`s

`c/lean_ui_cocoa.c` copies the raw fields of each `NSEvent` into a record; this module decides
what they mean, so the translation stays in Lean. Coordinates are logical `Sub` (`1/64` pt);
buttons, keysyms and modifier bits follow the Wayland backend so apps see the same events:

* buttons: AppKit button 0, 1, 2 → `BTN_LEFT` `0x110`, `BTN_RIGHT` `0x111`, `BTN_MIDDLE` `0x112`;
* keys: special keys by virtual key code, other keys by the code point of
  `characters` (X keysym `cp`, or `0x01000000 + cp` above Latin-1);
* modifiers: Shift `1`, Command `2` (the Ctrl bit, so Ctrl shortcuts are Command shortcuts),
  Option `4`, Control `8` (the Super bit), Caps Lock `16`;
* scrolling: precise (touchpad) deltas in points, wheel lines as 15 points, sign as Wayland's
  (positive `dy` scrolls the content up). AppKit's momentum events are dropped: LeanUI runs
  its own inertia after the `.scrollStop true` sent when the fingers lift.
-/

namespace LeanUI.Cocoa

open LeanUI.Wayland (readU32LE EventRun isPrintableKeyText)

/-- The window handle and the window state last reported, to emit only the changes. -/
structure CocoaWindow where
  window : USize := 0
  widthPt : Nat := 0
  heightPt : Nat := 0
  scale120 : Nat := 120
  focused : Bool := true
  pointerInside : Bool := false
  buttonsDown : Nat := 0
  mods : UInt32 := 0
  deriving Repr, Inhabited

/-- One raw `NSEvent` record from `lean_ui_cocoa_pump`. -/
structure RawEvent where
  type : UInt32
  flags : UInt32
  keyCode : UInt32
  button : UInt32
  isRepeat : Bool
  ms : UInt32
  phase : UInt32
  momentum : UInt32
  precise : Bool
  x : Int
  y : Int
  dx : Int
  dy : Int
  text : String

private def readI32 (b : ByteArray) (off : Nat) : Int :=
  let u := readU32LE b off
  if u ≥ 0x80000000 then (u.toNat : Int) - 0x100000000 else (u.toNat : Int)

/-- Split the records after the 20-byte header (malformed tails are dropped). -/
partial def decodeRecords (b : ByteArray) : Array RawEvent :=
  let rec go (off : Nat) (acc : Array RawEvent) : Array RawEvent :=
    if off + 56 > b.size then acc else
    let n := (readU32LE b (off + 52)).toNat
    if off + 56 + n > b.size then acc else
    let text := String.fromUTF8? (b.extract (off + 56) (off + 56 + n)) |>.getD ""
    let ev : RawEvent := {
      type := readU32LE b off, flags := readU32LE b (off + 4), keyCode := readU32LE b (off + 8)
      button := readU32LE b (off + 12), isRepeat := readU32LE b (off + 16) != 0
      ms := readU32LE b (off + 20), phase := readU32LE b (off + 24), momentum := readU32LE b (off + 28)
      precise := readU32LE b (off + 32) != 0
      x := readI32 b (off + 36), y := readI32 b (off + 40), dx := readI32 b (off + 44), dy := readI32 b (off + 48)
      text }
    go (off + 56 + n) (acc.push ev)
  go 20 #[]

/-- LeanUI modifier bits from `NSEventModifierFlags`. -/
def modsOfFlags (f : UInt32) : UInt32 :=
  (if f &&& 0x20000 != 0 then 1 else 0) ||| (if f &&& 0x100000 != 0 then 2 else 0) |||
  (if f &&& 0x80000 != 0 then 4 else 0) ||| (if f &&& 0x40000 != 0 then 8 else 0) |||
  (if f &&& 0x10000 != 0 then 16 else 0)

/-- X keysym of a special key, by macOS virtual key code. -/
def specialKeysym : UInt32 → Option UInt32
  | 36 | 76 => some 0xff0d | 48 => some 0xff09 | 51 => some 0xff08 | 53 => some 0xff1b
  | 117 => some 0xffff | 123 => some 0xff51 | 124 => some 0xff53 | 125 => some 0xff54
  | 126 => some 0xff52 | 115 => some 0xff50 | 119 => some 0xff57 | 116 => some 0xff55
  | 121 => some 0xff56 | 49 => some 0x20 | 122 => some 0xffbe | 120 => some 0xffbf
  | 99 => some 0xffc0 | 118 => some 0xffc1 | 96 => some 0xffc2 | 97 => some 0xffc3
  | 98 => some 0xffc4 | 100 => some 0xffc5 | 101 => some 0xffc6 | 109 => some 0xffc7
  | 103 => some 0xffc8 | 111 => some 0xffc9
  | _ => none

/-- Keysym of a key event: special keys by code, else the first code point of its text
(lowercased when Command or Control is held, as AppKit keeps Shift in `characters`). -/
def keysymOf (ev : RawEvent) (mods : UInt32) : UInt32 :=
  match specialKeysym ev.keyCode with
  | some k => k
  | none =>
    match ev.text.toList.head? with
    | none => 0
    | some c =>
      let c := if mods &&& 0xA != 0 then c.toLower else c
      if c.toNat < 0x20 then 0
      else if c.toNat < 0x100 then c.toNat.toUInt32 else (0x01000000 + c.toNat).toUInt32

/-- Translate one record. Returns the updated window state, the events and the run's axis
source (`1` touchpad, `0` wheel, `none` = keep). -/
def translateEvent (w : CocoaWindow) (ev : RawEvent) : CocoaWindow × Array Event × Option UInt32 := Id.run do
  let mods := modsOfFlags ev.flags
  let mut st := { w with mods }
  let mut out : Array Event := #[]
  let inside := ev.x ≥ 0 && ev.y ≥ 0 && ev.x < (w.widthPt * 64 : Nat) && ev.y < (w.heightPt * 64 : Nat)
  let btn : Nat := 0x110 + (if ev.button == 1 then 1 else if ev.button == 2 then 2 else ev.button.toNat)
  match ev.type with
  | 1 | 3 | 25 =>
    if inside then
      st := { st with buttonsDown := st.buttonsDown + 1, pointerInside := true }
      out := out ++ #[.time ev.ms, .pointerMove ev.x ev.y, .pointerButton ev.x ev.y btn true]
  | 2 | 4 | 26 =>
    if st.buttonsDown > 0 then
      st := { st with buttonsDown := st.buttonsDown - 1 }
      out := out ++ #[.time ev.ms, .pointerButton ev.x ev.y btn false]
  | 5 | 6 | 7 | 27 =>
    if inside || st.buttonsDown > 0 then
      st := { st with pointerInside := true }
      out := out ++ #[.time ev.ms, .pointerMove ev.x ev.y]
    else if st.pointerInside then
      st := { st with pointerInside := false }
      out := out.push .pointerLeave
  | 22 =>
    if ev.momentum == 0 then
      let k : Int := if ev.precise then 1 else 15
      let dx := -ev.dx * k
      let dy := -ev.dy * k
      if dx != 0 || dy != 0 then
        out := out ++ #[.time ev.ms, .scroll ev.x ev.y dx dy]
      if ev.precise && (ev.phase == 8 || ev.phase == 16) then
        out := out.push (.scrollStop true)
      return (st, out, some (if ev.precise then 1 else 0))
  | 10 | 11 =>
    let sym := keysymOf ev mods
    let down := ev.type == 10
    if down && mods &&& 2 != 0 && (sym == 0x71 || sym == 0x77) then
      out := out.push .closeRequested   -- Command-Q / Command-W
    else if sym != 0 then
      let state : KeyState := if !down then .released else if ev.isRepeat then .repeated else .pressed
      out := out.push (.key sym mods state)
      if down && !ev.text.isEmpty && isPrintableKeyText mods ev.text then
        out := out.push (.text ev.text)
  | 12 => if mods != w.mods then out := out.push (.modifiers mods)
  | _ => pure ()
  return (st, out, none)

/-- Translate one `lean_ui_cocoa_pump` result: window changes first (scale, size, focus,
close), then the input records, grouped into runs by axis source. -/
def translate (w : CocoaWindow) (b : ByteArray) (axisSource : UInt32) : CocoaWindow × Array EventRun := Id.run do
  if b.size < 20 then return (w, #[])
  let cw := (readU32LE b 0).toNat
  let ch := (readU32LE b 4).toNat
  let sc := (readU32LE b 8).toNat
  let key := readU32LE b 12 != 0
  let visible := readU32LE b 16 != 0
  let mut head : Array Event := #[]
  if sc > 0 && sc != w.scale120 then head := head.push (.scale sc)
  if cw > 0 && ch > 0 && (cw != w.widthPt || ch != w.heightPt) then head := head.push (.resize cw ch)
  if key != w.focused then head := head.push (.windowFocus key)
  if !visible then head := head.push .closeRequested
  let mut st := { w with widthPt := if cw > 0 then cw else w.widthPt, heightPt := if ch > 0 then ch else w.heightPt,
                         scale120 := if sc > 0 then sc else w.scale120, focused := key }
  let mut runs : Array EventRun := #[]
  let mut src := axisSource
  let mut cur := head
  for ev in decodeRecords b do
    let (st', evs, src?) := translateEvent st ev
    st := st'
    if let some s := src? then
      if s != src && !cur.isEmpty then
        runs := runs.push ⟨src, cur⟩
        cur := #[]
      src := s
    cur := cur ++ evs
  runs := runs.push ⟨src, cur⟩
  return (st, runs)

end LeanUI.Cocoa
