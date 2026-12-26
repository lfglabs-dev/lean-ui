import LeanUI.Headless
import LeanUI.Runtime

/-!
# LeanUI.Live — run a `Headless.App` in a real window

The same `init` / `update` / `view` that `LeanUI.Headless` renders to PNGs, driven by the platform
runtime instead of scripted steps: a Wayland window on Linux, a Cocoa window on macOS. The runtime
turns clicks and Enter/Space on focusable widgets into `.activate id`, so an app written for the
headless examples needs no change.
-/
namespace LeanUI.Live

open LeanUI
open LeanUI.Headless
open LeanUI.Kit.Shaper

/-- Events that may change an app's state; others (pointer motion, time stamps) repaint nothing. -/
def mayChangeState : Event → Bool
  | .activate .. | .text .. | .key .. | .preedit .. | .imeBatch .. | .composerReturn .. => true
  | _ => false

/-- Open a window of `widthPx`x`heightPx` logical pixels titled `title` and run `app` in it until
it is closed. Returns the process exit code. -/
def runApp {σ : Type} (app : App σ) (title : String) (widthPx heightPx : Nat)
    (theme : Theme := Theme.obsidianDark) : IO UInt32 := do
  let fonts ← openFonts
  try
    let cfg : Runtime.RuntimeConfig := { title, width := widthPx, height := heightPx, headless := false }
    let rt0 ← Runtime.openWindowRuntime cfg s!"org.leanui.{title}" app.init
    let onEvent (rt : Runtime.RuntimeState σ) (st : σ) (ev : Event) : σ × Damage :=
      if mayChangeState ev then (app.update st ev, some rt.viewportDeviceRect) else (st, none)
    let view (rt : Runtime.RuntimeState σ) : IO (Runtime.FrameView × List Runtime.ScrollRegion) := do
      let sc := max 1 rt.wayland.scale120
      let opts : Options := {
        widthPx := rt.wayland.pendingW, heightPx := rt.wayland.pendingH, scale120 := sc,
        theme, focus := rt.focus }
      let fr ← layoutFrame fonts rt.atlas opts (app.view theme rt.app)
      return ((fr.atlas, theme.palette.canvas, fr.out.prims, fr.out.hitRegionsSub, fr.out.focusableOrder), [])
    let rtEnd ← Runtime.runWindow rt0 onEvent view
    Runtime.shutdownRuntime rtEnd
    return 0
  finally
    fonts.close

/-- `example-*` entry point: `--live` opens the app in a window (`--light` for the light theme);
anything else renders the PNG screenshots as before. -/
def runExample {σ : Type} (app : App σ) (d : Demo) (args : List String) : IO UInt32 :=
  if args.contains "--live" then
    runApp app d.name d.widthPx d.heightPx (if args.contains "--light" then Theme.alabasterLight else Theme.obsidianDark)
  else Headless.runExample d args

end LeanUI.Live
