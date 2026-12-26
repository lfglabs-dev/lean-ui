import Lake
open System Lake DSL

package «lean-ui» where
  version := v!"0.1.0"
  -- Lean links with its own clang and an old glibc sysroot that does not search the system library
  -- directories, so name the usual ones (a missing directory is ignored). They go through `-Wl,-L`
  -- so they sort after Lean's own `-L` directories: a plain `-L` would put the system
  -- `libc_nonshared.a` ahead of the sysroot's and break `_start`. The system libraries need newer
  -- glibc symbols than that sysroot declares; they bind at run time against the system glibc, so
  -- `--allow-shlib-undefined` is needed at link time.
  -- macOS: no Wayland or xkbcommon; the text libraries come from Homebrew's prefix, and the Cocoa
  -- shim needs AppKit. Lean's bundled lld has no SDK search path, so the Command Line Tools SDK is
  -- named. turbo-lean's static config gate accepts this only as one line.
  moreLinkArgs := if System.Platform.isOSX then #[if System.Platform.target.startsWith "aarch64" then "-L/opt/homebrew/lib" else "-L/usr/local/lib", "-lfreetype", "-lharfbuzz", "-lfontconfig", "-F/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/System/Library/Frameworks", "-L/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk/usr/lib", "-lobjc", "-framework", "AppKit", "-framework", "CoreGraphics", "-framework", "CoreFoundation"] else #["-Wl,-L/usr/lib/x86_64-linux-gnu", "-Wl,-L/usr/lib/aarch64-linux-gnu", "-Wl,-L/usr/lib64", "-Wl,-L/usr/lib", "-Wl,--allow-shlib-undefined", "-lwayland-client", "-lxkbcommon", "-lfreetype", "-lharfbuzz", "-lfontconfig", "-ldl"]

@[default_target]
lean_lib «LeanUI» where
  roots := #[`LeanUI, `LeanUI.V2Defs, `LeanUI.Swapchain, `LeanUI.Kit]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

/-- Proof shards. Built separately so an open `sorry` never blocks the runtime library. -/
lean_lib «LeanUISpec» where
  roots := #[`LeanUI.Spec.LayoutSpec, `LeanUI.Spec.DamageSpec, `LeanUI.Spec.SceneDamageSpec, `LeanUI.Spec.FocusSpec, `LeanUI.Spec.AtlasSpec, `LeanUI.Spec.SwapchainSpec, `LeanUI.Spec.MutantSuite, `LeanUI.Spec.EngineV2Spec, `LeanUI.Spec.WidgetKitSpec, `LeanUI.Spec.SelectionSpec, `LeanUI.Spec.MutantSuiteV2, `LeanUI.Spec.PointerInputSpec, `LeanUI.Spec.ScrollReachabilitySpec, `LeanUI.Spec.ClusterCaretSpec, `LeanUI.Spec.FenwickHeightSpec, `LeanUI.Spec.StagePartitionSpec, `LeanUI.Spec.RuntimeLifecycleSpec, `LeanUI.Spec.WordMotionSpec, `LeanUI.Spec.FocusGraphemeShadowSpec, `LeanUI.Spec.KitComposerCacheSpec, `LeanUI.Spec.ShaperPasteNavSpec, `LeanUI.Spec.PointerScaleCoalesceSpec, `LeanUI.Spec.CommandPaletteLruCoalesceSpec, `LeanUI.Spec.WebViewRecoveryWindowStopsSpec, `LeanUI.Spec.KitScrollInertiaSpec, `LeanUI.Spec.SmoothSamplingSpec, `LeanUI.Spec.VirtualMediaSpec, `LeanUI.Spec.ShellControllerSpec]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

/-- Native Wayland + Vulkan + HarfBuzz/FreeType runtime library (links against `c/lean_ui_*.o`). -/
lean_lib «LeanUIRuntime» where
  roots := #[`LeanUI.FFI, `LeanUI.Json, `LeanUI.WebView, `LeanUI.Wayland, `LeanUI.Cocoa, `LeanUI.Text, `LeanUI.Shaders, `LeanUI.VulkanStructs, `LeanUI.VulkanDevice, `LeanUI.VulkanSwapchain, `LeanUI.VulkanPipeline, `LeanUI.Vulkan, `LeanUI.Runtime, `LeanUI.Canary, `LeanUI.SelfTest, `LeanUI.Kit.Shaper, `LeanUI.Headless, `LeanUI.Live, `LeanUI.Kit.TokensMain, `LeanUI.Kit.GoldenDemo]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

/-- Reference demo shell (`LeanUIDemo.*`) kept separate so consumers defining `OrbDesktop.*` never collide. -/
lean_lib «LeanUIDemo» where
  roots := #[`LeanUIDemo.State, `LeanUIDemo.Chrome, `LeanUIDemo.Screens, `LeanUIDemo.Main]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

/-- Example apps in `Examples/` (counter, todo, dashboard) and the scene registry behind `lean-ui-render`.
Every module under `Examples/` is built, so a new example needs no lakefile edit. -/
lean_lib «LeanUIExamples» where
  roots := #[`Examples.Registry]
  globs := #[.submodules `Examples]
  leanOptions := #[⟨`warningAsError, true⟩]
  precompileModules := false

-- C11 leaf shims in `../c` (each <= 220 LOC, `-std=gnu11 -O2 -Wall -Wextra -Werror`).
-- Inlined inside `extern_lib` (no top-level `target` blocks) so `turbo-lean` untrusted
-- static Lake config validation accepts prebuilt `liblean_ui_c.a`.
extern_lib liblean_ui_c pkg := do
  let cDir := pkg.dir / ".." / "c"
  let leanIncludeDir ← getLeanIncludeDir
  let cc := (← IO.getEnv "LEAN_CC").getD "cc"
  let baseInc := #["-I", leanIncludeDir.toString, "-I", cDir.toString]
  let cFlags := #["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-fPIC"]
  -- macOS has no Wayland: link a stub whose entry points all report it unavailable.
  let wlSrc := if System.Platform.isOSX then "lean_ui_wayland_stub.c" else "lean_ui_wayland.c"
  let wlO ← buildO (pkg.buildDir / "c" / "lean_ui_wayland.o") (← inputTextFile <| cDir / wlSrc) baseInc cFlags cc
  -- FreeType and HarfBuzz keep their headers in a subdirectory; LEANUI_TEXT_CFLAGS overrides
  -- the system locations (Nix store paths, a private sysroot).
  let textFlags : Array String :=
    match (← IO.getEnv "LEANUI_TEXT_CFLAGS") with
    | some f => ((f.splitOn " ").filter (· ≠ "")).toArray
    | none => if System.Platform.isOSX then
        #["-I/usr/local/include/freetype2", "-I/usr/local/include/harfbuzz", "-I/usr/local/include",
          "-I/opt/homebrew/include/freetype2", "-I/opt/homebrew/include/harfbuzz", "-I/opt/homebrew/include"]
      else #["-I/usr/include/freetype2", "-I/usr/include/harfbuzz"]
  let txO ← buildO (pkg.buildDir / "c" / "lean_ui_text.o") (← inputTextFile <| cDir / "lean_ui_text.c") (baseInc ++ textFlags) cFlags cc
  -- The CPU rasterizer helpers must round exactly like the shader: no fused multiply-add.
  let vkO ← buildO (pkg.buildDir / "c" / "lean_ui_vulkan.o") (← inputTextFile <| cDir / "lean_ui_vulkan.c") baseInc #["-std=gnu11", "-O2", "-Wall", "-Wextra", "-Werror", "-ffp-contract=off", "-fPIC"] cc
  let vkBridgeO ← buildO (pkg.buildDir / "c" / "lean_ui_vk_bridge.o") (← inputTextFile <| cDir / "lean_ui_vk_bridge.c") baseInc cFlags cc
  let wvO ← buildO (pkg.buildDir / "c" / "lean_ui_webview.o") (← inputTextFile <| cDir / "lean_ui_webview.c") baseInc cFlags cc
  let wvIpcO ← buildO (pkg.buildDir / "c" / "lean_ui_webview_ipc.o") (← inputTextFile <| cDir / "lean_ui_webview_ipc.c") baseInc cFlags cc
  let wvSpawnO ← buildO (pkg.buildDir / "c" / "lean_ui_webview_spawn.o") (← inputTextFile <| cDir / "lean_ui_webview_spawn.c") baseInc cFlags cc
  let cocoaO ← buildO (pkg.buildDir / "c" / "lean_ui_cocoa.o") (← inputTextFile <| cDir / "lean_ui_cocoa.c") baseInc cFlags cc
  buildStaticLib (pkg.staticLibDir / nameToStaticLib "lean_ui_c") #[wlO, txO, vkO, vkBridgeO, wvO, wvIpcO, wvSpawnO, cocoaO]

/-- Reference shell: `--headless-golden(-all)` PNG runner and `--bench`. -/
lean_exe «orb-desktop-demo» where
  root := `LeanUIDemo.Main
  supportInterpreter := false

/-- Headless renderer self-test: `Prim.image` CPU texels and CPU vs Vulkan readback, including
DMA-BUF import (exit code 0 = pass). -/
lean_exe «lean-ui-selftest» where
  root := `LeanUI.SelfTest
  supportInterpreter := false

/-- Deterministic `tokens.json` exporter for `LeanUI.Kit.Theme` (`Operational`, `Editorial`, `Darkroom`). -/
lean_exe «leanui-tokens» where
  root := `LeanUI.Kit.TokensMain
  supportInterpreter := false

/-- Headless Dark & Light PNG verification suite for `LeanUI.Kit` components. -/
lean_exe «leanui-kit-goldens» where
  root := `LeanUI.Kit.GoldenDemo
  supportInterpreter := false

/-- `lean-ui-render --scene <name> --scale <n> --out x.png`: draw a scene to a PNG without a window,
or dump its widget tree and layout as JSON. -/
lean_exe «lean-ui-render» where
  root := `Examples.RenderMain
  supportInterpreter := false

/-- Example binaries: each renders its initial and scripted states to PNGs. -/
lean_exe «example-counter» where
  root := `Examples.CounterMain
  supportInterpreter := false

lean_exe «example-todo» where
  root := `Examples.TodoMain
  supportInterpreter := false

lean_exe «example-dashboard» where
  root := `Examples.DashboardMain
  supportInterpreter := false
