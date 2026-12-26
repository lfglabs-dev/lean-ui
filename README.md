<p align="center">
  <img src="logo.svg" width="128" alt="lean-ui" />
</p>

<h1 align="center">lean-ui</h1>

<p align="center">
  <strong>Experimental GPU-accelerated desktop UI framework written in Lean 4 (Wayland or Cocoa, Vulkan 1.3, HarfBuzz/FreeType).</strong>
</p>

<p align="center">
  <a href="https://veritylabs.dev/tools"><b>The Verity Lean Stack</b></a><br/>
  <a href="https://github.com/Th0rgal/turbo-lean">turbo-lean</a> ·
  <a href="https://github.com/Th0rgal/lean-native">lean-native</a> ·
  <a href="https://github.com/Th0rgal/lean-sys">lean-sys</a> ·
  <b>lean-ui</b>
</p>

`lean-ui` draws desktop windows from Lean 4 code. You describe a screen as a tree of boxes, text and
icons; `lean-ui` lays it out, turns it into GPU draw commands and shows it in a Wayland window, or
writes it to a PNG without any window at all. There is no browser, no JavaScript and no HTML/CSS in
the way: the layout, scrolling, focus and redraw logic is ordinary Lean code, and the core of it
(small pure functions over integers) has machine-checked proofs.

The goal is **speed** (talk to the compositor and the GPU directly instead of wrapping a browser) and
**fewer recurring UI bugs** (scroll jumps, lost focus, stale pixels), by proving theorems about the
functions that decide those things. It is not about security. The proofs have a limited scope, spelled
out in [What is proven](#what-is-proven-and-what-is-not).

> [!NOTE]
> `lean-ui` is experimental and moves fast. It is not a stable general-purpose toolkit yet. It
> drives a few desktop applications written by the same authors (see [Use cases](#use-cases)).

<table>
  <tr>
    <td><img src="docs/screenshots/kit/kit_operational_shell_dark.png" alt="Operational shell, dark"/></td>
    <td><img src="docs/screenshots/kit/kit_command_palette_light.png" alt="Command palette, light"/></td>
  </tr>
  <tr>
    <td align="center"><sub>App shell with sidebar, toolbar and a photo grid (dark)</sub></td>
    <td align="center"><sub>Command palette over the same shell (light)</sub></td>
  </tr>
</table>

These are the `LeanUI.Kit` goldens (`leanui-kit-goldens`, rendered headless through Vulkan on Mesa
lavapipe). All eight, dark and light, are in [`docs/screenshots/kit/`](docs/screenshots/kit/).

## Quick Start (Ubuntu 24.04)

```bash
git clone https://github.com/Th0rgal/lean-ui && cd lean-ui
scripts/setup-ubuntu.sh        # apt packages, the Lean toolchain, turbo-lean (1 to 2 minutes)
scripts/build.sh               # libraries, proof shards, executables (1 to 2 minutes from cold)
lean/.lake/build/bin/lean-ui-selftest                              # prints "lean-ui self-test: ok"
lean/.lake/build/bin/lean-ui-render --scene todo --out todo.png    # a PNG, no window needed
```

That is all: no GPU, display or compositor is required. Without a GPU, Vulkan runs on Mesa's
software driver (`lavapipe`, from the `mesa-vulkan-drivers` package), which the Vulkan loader finds on
its own. `lean-ui-render --cpu` skips Vulkan entirely. The selftest prints a line such as `DMA-BUF import
failed, showing the placeholder` on lavapipe, which has no DMA-BUF support; it is expected and the test
still ends with `ok`.

`setup-ubuntu.sh` installs `lake` and `turbo-lean` under `~/.elan/bin` and `~/.local/bin`. `build.sh` finds them
itself; for commands you type (`lake`, `turbo-lean audit-spec ...`) run
`export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"` first, and put it in `~/.bashrc`.

`scripts/setup-ubuntu.sh --check` only reports what is missing. On other distributions, install the
equivalents of the packages it lists, then run it with `--check`. With Nix, `nix develop` provides the
same toolchain (see [Nix](#nix)).

If a render shows boxes but no text, no font was found: install `fonts-dejavu-core` and
`fonts-ibm-plex` (the setup script does).

## macOS

Tested on macOS 15 (Intel, AMD Radeon Pro 5500M). The same code builds and runs natively: windows
are Cocoa (`c/lean_ui_cocoa.c`), the GPU path is Vulkan through MoltenVK on a `CAMetalLayer`, and
everything falls back to the CPU rasteriser when Vulkan is missing.

```bash
curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
brew install freetype harfbuzz fontconfig pkgconf molten-vk   # molten-vk is optional (GPU)
brew install --cask font-ibm-plex-sans font-ibm-plex-mono font-dejavu font-lilex
xcode-select --install            # the Command Line Tools SDK, linked by the lakefile
scripts/build.sh
lean/.lake/build/bin/example-counter --live                     # a window; also todo, dashboard
lean/.lake/build/bin/orb-desktop-demo --live
```

`LEANUI_LOG_BACKEND=1` prints the backend and GPU a window picked. Not yet on macOS: IME
(`NSTextInputClient`), the clipboard, cursor shapes and the web view. Command is reported as the
Ctrl modifier bit and Control as Super, so Ctrl shortcuts are Command shortcuts; Command-Q and
Command-W close the window. Install elan with its script: Homebrew's `elan-init` builds LLVM from
source on Intel.

## Examples

Three small apps in [`lean/Examples/`](lean/Examples/), each a model, an `update` function and a pure
`view`. Each builds to its own binary that renders the initial state and the state after some
scripted clicks, headless:

```bash
lean/.lake/build/bin/example-counter   --out out     # out/counter_initial.png, out/counter_after.png
lean/.lake/build/bin/example-todo      --out out
lean/.lake/build/bin/example-dashboard --out out
```

<table>
  <tr>
    <td><img src="docs/screenshots/examples/counter_after.png" alt="counter"/></td>
    <td><img src="docs/screenshots/examples/todo_after.png" alt="todo"/></td>
  </tr>
  <tr>
    <td><img src="docs/screenshots/examples/dashboard_after.png" alt="dashboard"/></td>
    <td><img src="docs/screenshots/examples/todo_light.png" alt="todo, light"/></td>
  </tr>
</table>

| Example | Shows | Source |
| :--- | :--- | :--- |
| `counter` | state, three buttons, tabular numbers | [`Counter.lean`](lean/Examples/Counter.lean) |
| `todo` | a list, filter tabs, toggles, text input events | [`Todo.lean`](lean/Examples/Todo.lean) |
| `dashboard` | cards, a bar chart and a table made from plain boxes, date-range tabs | [`Dashboard.lean`](lean/Examples/Dashboard.lean) |

To write your own, copy `Counter.lean` to `lean/Examples/<Name>.lean` (every file under `lean/Examples/`
is built, so there is no build file to edit), change `State`, `update` and `view`, add its `Demo` to
[`Registry.lean`](lean/Examples/Registry.lean), then run `scripts/build.sh` and
`lean-ui-render --scene <name> --out <name>.png`. The API is mapped in [`docs/API.md`](docs/API.md).

### Rendering and inspecting from the command line

`lean-ui-render` (at `lean/.lake/build/bin/lean-ui-render`; the commands below assume that directory is
on your `PATH`) draws a scene to a PNG and can dump the widget tree and the computed layout as JSON,
which is what an agent or a test uses when it cannot look at the picture:

```bash
lean-ui-render --list
lean-ui-render --scene dashboard --scale 2 --light --out dashboard.png
lean-ui-render --scene todo --events "click:12,text:Buy milk" --out todo.png   # replay input first
lean-ui-render --scene todo --dump-tree                                         # widget tree
lean-ui-render --scene todo --dump-layout                                       # one JSON object: layout, hitRegions, focusOrder
```

`--events` replays scripted input before rendering: `click:<widget id>`, `click@<x>,<y>` (logical
pixels; hits whatever widget is under the point) and `text:<utf8>`, comma-separated. `--scale` takes
`1`, `1.5`, `2`, ... Run it with `--help` for everything.

## How it works

```text
your state ──view──▶ widget tree ──layout──▶ boxes ──lower──▶ draw list ──▶ Vulkan (or CPU) ──▶ window / PNG
            pure Lean        pure Lean       pure Lean   pure Lean      GPU shader / CPU rasteriser
```

Everything up to the draw list is pure Lean code over exact integers: layout, fractional HiDPI
scaling (`scale120`, in units of 1/120), hit-testing, focus, scrolling, damage tracking. That makes it
fast to test and possible to prove things about. Only the last step, and the talk to the compositor,
leaves Lean.

- **Direct Wayland and Vulkan.** Lean calls `libwayland-client` and `libvulkan` through a few small C
  shims. Rounded rectangles, borders, shadows, clips, images and glyphs are drawn in one instanced
  2D signed-distance-field pass ([`shaders/scene_sdf.glsl`](shaders/scene_sdf.glsl)); text is shaped
  by HarfBuzz and rasterised by FreeType into a shared glyph atlas.
- **No idle work.** A tree of damage rectangles marks what changed. The Wayland frame callback is
  gated on "something needs redrawing", so a window with nothing happening schedules no frames
  (`quiescent_redraws = 0` in the benchmark below).
- **A CPU reference renderer.** The same draw list can be rasterised on the CPU. It is the
  fallback without Vulkan, and the oracle the GPU output is compared to.
- **Optional web pane.** Lean and Vulkan always own the window. If one pane really needs HTML, an
  out-of-process WPE WebKit host (`webview-host/`) hands its frames to a Vulkan texture. Apps
  that never ask for it never link or start WebKit.

## What is Lean, and what is not

| Part | Language | Size | Notes |
| :--- | :--- | ---: | :--- |
| Layout, scene, widgets, text atlas, Wayland protocol marshalling, Vulkan orchestration, runtime, app kit | Lean 4 | about 25,200 lines | hand-written, in `lean/LeanUI*`, `lean/Examples` (includes the 552 lines of proven kernels) |
| Specifications and proofs | Lean 4 | about 4,200 lines | the 16 files in [`lean/LeanUI/Spec/`](lean/LeanUI/Spec/) |
| Embedded SPIR-V for the shaders | Lean 4 (generated) | 614 lines (77 KB) | produced by `scripts/gen_leanui_shaders.py` |
| System-library shims | C11 | 1,339 lines in 7 `.c` files (each at most 220), plus 324 lines of headers | in [`c/`](c/); 54 `@[extern]` bindings |
| Shaders | GLSL | 313 lines | [`shaders/`](shaders/) |
| Out-of-process web host (optional) | C | 3,251 lines | [`webview-host/`](webview-host/), not needed for anything above |
| Build and check scripts | Python, Bash, Nix | about 1,500 lines | [`scripts/`](scripts/), [`flake.nix`](flake.nix) |

So it is written *in* Lean, not *only* in Lean: the C shims and the system libraries they call
(Wayland, xkbcommon, FreeType, HarfBuzz, Fontconfig, Vulkan and the GPU driver) are outside the
proofs. The full list of what is trusted is in [TRUSTED.md](TRUSTED.md). Line counts are from `wc -l`
on this commit.

## What is proven, and what is not

The 16 files in [`lean/LeanUI/Spec/`](lean/LeanUI/Spec/) contain 305 specifications (theorems and
two-sided "mutant" checks that a deliberately broken version fails). `turbo-lean --json audit-spec
--require-nonempty lean/LeanUI/Spec/*.lean` checks them all with `0 sorry` and `0 native_decide`.
Lean's kernel checks every theorem. They cover:

- the small kernel modules [`Kernel.lean`](lean/LeanUI/Kernel.lean) and
  [`V2Defs.lean`](lean/LeanUI/V2Defs.lean) (about 550 lines): flex distribution and clamping, device
  pixel rounding, damage union and `needsRedraw`, hit-testing, focus ownership and modal traps,
  glyph-atlas shelf allocation, scroll clamping, the damage tree and the flex arena;
- a few self-contained modules: the swapchain state machine, the multi-selection reducer, caret and
  cluster mapping, the Fenwick height index behind virtual lists, pointer routing, and a few widget
  models.

For example: a clean damage tree never requests a redraw (`allClean_no_redraw`); damage rectangles
rounded outward cover every changed pixel at `1.0x`, `1.5x`, `1.6x` and `2.0x`
(`cullSubtreeDamage_covers_px`); modal focus traps confine focus.

What this does **not** mean:

- The other ~24,700 lines of hand-written Lean (everything above except the kernels and `Spec/`) have
  no theorems of their own, bar one small lemma in `Runtime.lean`: the flexbox driver `Layout.lean`,
  scene lowering, the widgets, text, Wayland and Vulkan code. They call the proven functions; the
  proofs say nothing about how they call them.
- The proofs live in their own Lake target (`LeanUISpec`) that nothing imports. A change that breaks
  a theorem is caught only by building it, which CI does.
- The audit's "tight" verdict is a review aid, not a proof. For the 305 specs, `audit-spec` labels 304
  negative witnesses and 212 positive witnesses `heuristic_unverified_*` (one negative witness is
  checked by evaluation, 93 positive witnesses are "unconstrained domain, no preconditions"). It does
  not show that a statement says what the author meant.
- GPU output is not proven. It is compared to the CPU reference on 36 screens (below).

## Measured numbers

Measured on an 8-vCPU AMD EPYC virtual machine, Ubuntu 24.04, **no GPU**: Vulkan is Mesa lavapipe
(software). A hardware driver will give different numbers, so treat them as a sanity check.

| What | Result | How |
| :--- | :--- | :--- |
| GPU output vs CPU reference, 36 golden screens | `min SSIM = 0.999982` (required: at least `0.985`) | `orb-desktop-demo --headless-golden-all <cpu> --gpu-readback <gpu>`, then `scripts/diff_goldens.py` |
| Cold start to first frame, 400 work units | `14.4 ms` | `scripts/bench_desktop.sh --bin lean/.lake/build/bin/orb-desktop-demo --runs 20` |
| Frame time p50 / p99 | `1.96 ms` / `3.59 ms` | same |
| Memory (RSS), benchmark process | `24.7 MiB` | same; the CPU-raster path, no Vulkan device |
| Memory (RSS), one-shot render through lavapipe | `153 MiB` peak | `lean-ui-render --scene counter`; lavapipe's LLVM JIT dominates. The same render with `--cpu` peaks at `27 MiB` |
| Redraws while nothing changes | `0` | `quiescent_redraws` in the same benchmark |
| Errors | `0` | `error_count` in the same benchmark |

Earlier versions of this README quoted `~14 MiB` and `~5.4 ms`; those figures were not reproducible
and are withdrawn. The GTK4 + WebKitGTK baseline that `bench_desktop.sh` prints (`620 ms` cold,
`340 MiB`) is a constant recorded in the script on a different machine, not measured by this
repository's CI.

## Known limitations

- **No bidirectional text.** `c/lean_ui_text.c` asks HarfBuzz to guess one direction per run
  (`hb_buffer_guess_segment_properties`) and there is no Unicode bidi reordering. Arabic and Hebrew
  are shaped but laid out in the wrong visual order, and mixed-direction lines are wrong.
- **Emoji presentation selectors are ignored.** `❤️` (U+2764 U+FE0F) renders text-style, because
  font fallback only runs when a glyph is missing and U+FE0F is not consulted.
- **No automated test of a live window.** CI renders headless. Pointer, keyboard, IME and clipboard
  through a real compositor are checked by hand; an attempt to script them in headless `sway` with
  lavapipe and `grim` was inconclusive. The event reducers themselves are pure and are exercised by
  `--events` replay and by the specs.
- **Wayland on Linux, Cocoa on macOS.** There is no X11 or Windows backend; see [macOS](#macos)
  for what the Cocoa backend lacks.
- **Fonts.** The intended look uses IBM Plex Sans, Lilex and Michelangelus. Without them, Fontconfig
  falls back (to DejaVu on a stock Ubuntu install) and metrics differ.
- **The examples render headless by default.** They render and replay input without opening a
  window; `--live` runs the same app in a window (`LeanUI.Live.runApp`, over `Runtime.runWindow`).

## Use cases

`lean-ui` was built to replace Electron, Tauri and GTK/WebKit wrappers across a personal Linux
desktop stack:

- **Agent orchestration ([`Th0rgal/orb`](https://github.com/Th0rgal/orb))**: streaming transcripts, a command palette, diffs and native chrome, with an optional embedded web canvas.
- **Photo library and camera tethering ([`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos), [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge))**: GPU-drawn virtualised masonry grids, two-tier thumbnail caches and multi-selection.
- **Notes and messaging ([`Th0rgal/scribe`](https://github.com/Th0rgal/scribe))**: variable-height virtualised timelines and a multi-line editor with IME preedit and undo.

## Where things are

| Path | Contents |
| :--- | :--- |
| [`lean/LeanUI/`](lean/LeanUI/) | Core types (`Defs.lean`), proven kernels (`Kernel.lean`, `V2Defs.lean`), style, layout, scene, runtime, Wayland, text, Vulkan, `Headless.lean` |
| [`lean/LeanUI/Widgets/`](lean/LeanUI/Widgets/), [`Kit/`](lean/LeanUI/Kit/) | Reusable widgets (`VirtualList`, `RichText`, `CodeBlock`, `DiffViewer`, `Composer`, ...) and the app kit (`AppShell`, theme, toolbar, command palette, context menu) |
| [`lean/Examples/`](lean/Examples/) | The example apps and the scene registry behind `lean-ui-render` |
| [`lean/LeanUI/Spec/`](lean/LeanUI/Spec/) | The 16 specification shards |
| [`c/`](c/), [`shaders/`](shaders/) | C11 shims and GLSL shaders |
| [`webview-host/`](webview-host/), [`nix/`](nix/) | Optional WPE WebKit host and the Nix packages |
| [`docs/API.md`](docs/API.md) | A map of the Lean API: widgets, layout, scene, input, rendering |
| [`docs/benchmarks/`](docs/benchmarks/) | Benchmark results: [Orb on lean-ui vs T3 Code](docs/benchmarks/2026-12-17-orb-vs-t3.md) (startup, RAM, idle CPU, typing) |
| [`AGENTS.md`](AGENTS.md) | Instructions for coding agents and contributors: build, render, test, rules |
| [`TRUSTED.md`](TRUSTED.md) | Everything trusted without a proof |

## Nix

```bash
nix develop            # the pinned Lean toolchain, C toolchain, libraries, git, bubblewrap, lavapipe
scripts/build.sh
nix build              # the packaged lean-ui (selftest, demo, goldens)
```

## Contributing

Pull requests are classified automatically into `tier:docs-only`, `tier:mechanical-only` (fast-tracked)
and `tier:spec-or-tcb-delta` (a 30-second Spec Brief and `CODEOWNERS` review). Details and the rules
are in [CONTRIBUTING.md](CONTRIBUTING.md). The local check a PR must pass:

```bash
scripts/setup-ubuntu.sh --contributor     # Git >= 2.46 and bubblewrap, which pr-verify needs
turbo-lean --json audit-spec --require-nonempty lean/LeanUI/Spec/*.lean
turbo-lean pr-verify --project-dir lean --base origin/main    # upstream/main if origin is your fork
```

`pr-verify` compares your tree with `--base`; its default base is `HEAD`, which compares the tree with
itself and proves nothing. With Ubuntu's stock Git (older than 2.46), `audit-spec` also prints
`trusted Git unavailable ... edit-locality is disabled`: that is expected, the result is still
`"ok": true`, and `--contributor` installs a newer Git.

[Find available work, see who has claimed it, or request a maintainer decision.](CONTRIBUTING.md#start-here)

## License

[MIT](LICENSE).

## The Verity Lean Stack

`lean-ui` is part of **[The Verity Lean Stack](https://veritylabs.dev/tools)**, an open-source Lean 4 toolchain, runtime, compiler and application ecosystem:

### Core Toolchain & Runtimes

| Repository | Role |
| --- | --- |
| [`Th0rgal/turbo-lean`](https://github.com/Th0rgal/turbo-lean) | Content-addressed incremental Lean 4 build DAG engine, rolling GitHub Release CAS sync (`turbo-lean cache pull` / `push`), shared-RAM CoW Zygote MCP workers, sandboxed `pr-verify` / `ci-verify` with `[verify] protected_paths`, and `audit-spec --proved-runs` / `spec-card` / CPU `fast-check` |
| [`Th0rgal/lean-native`](https://github.com/Th0rgal/lean-native) | Standalone formally verified optimizing compiler backend (`Lean.Compiler.LCNF` → `LNIR0` → `LLVMAst`, `--backend=lnir\|lake-llvm\|hybrid`, offline `lean-native optimize` with `@[csimp]` certs, plus opt-in Metal/CUDA/TPU/MCU targets) |
| [`Th0rgal/lean-sys`](https://github.com/Th0rgal/lean-sys) | Standalone `0 import Lean`, `libleanrt.a`-only verified systems & wire runtime (crash-atomic WAL/CAS/LSM storage, `ShmRing` IPC, zero-copy JSON/JSON-RPC 2.0, HTTP/1.1 Keep-Alive, Landlock sandboxing, and unboxed C-ABI safety gates) |
| [`Th0rgal/lean-ui`](https://github.com/Th0rgal/lean-ui) *(this repo)* | GPU-accelerated native UI engine in Lean 4 (Wayland, Vulkan 1.3 SDF pipeline, HarfBuzz/FreeType, `LeanUI.Kit`, optional WPE DMA-BUF WebView) with kernel-checked specifications for layout, damage, focus, text, selection and widget kernels |

### Verified Compilers, Platforms & Applications

| Repository | Role |
| --- | --- |
| [`Th0rgal/orb`](https://github.com/Th0rgal/orb) | Multi-agent orchestration platform (`OrbCore`, `OrbNode`, `OrbLocald`) backed by a formal Lean 4 decision kernel (`Orb/Kernel.lean`), native desktop shell, and Jetpack Compose Android client |
| [`lfglabs-dev/verity`](https://github.com/lfglabs-dev/verity) | Formally verified EVM smart-contract compiler and embedded DSL in Lean 4 with Solidity import and differential validation |
| [`Th0rgal/lean-ffmpeg`](https://github.com/Th0rgal/lean-ffmpeg) | Standalone in-process Lean 4 multimedia engine (`lffmpeg` / `LeanAV`) with formally verified demuxing, decoding, filters, and muxing |
| [`Th0rgal/folio-photos`](https://github.com/Th0rgal/folio-photos) + [`Th0rgal/fuji-bridge`](https://github.com/Th0rgal/fuji-bridge) | Sovereign local-first photo library and Fujifilm X-series camera bridge built on `lean-sys`, `lean-ui` desktop shells, and Jetpack Compose Android clients |
| [`Th0rgal/scribe`](https://github.com/Th0rgal/scribe) | Local-first Markdown, LaTeX, and multi-speaker voice notes app with hybrid Lean 4 / `lean-ui` desktop chrome (`ScribeDesktop`), `scribe-locald`, and Android client |
| [`lfglabs-dev/lean-silicon`](https://github.com/lfglabs-dev/lean-silicon) | Traceable Lean 4-to-RTL hardware assurance chain for a physical scalar coprocessor for `leanVM-b` (`LSC-1` and Tiny Tapeout SKY130 `LSC-1µ`) |
