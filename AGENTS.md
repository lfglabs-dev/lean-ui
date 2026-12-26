# lean-ui: instructions for coding agents and contributors

`lean-ui` is a GPU-accelerated desktop UI framework written in Lean 4 (`v4.37.1`): Wayland, Vulkan 1.3,
HarfBuzz/FreeType, small C11 shims for the system libraries. A screen is a pure function from state to
a `WidgetNode` tree; layout, scene lowering, hit-testing, focus, scrolling and damage are pure Lean
code over exact integers. `CLAUDE.md` is a symlink to this file.

Read [README.md](README.md) for what it is, [docs/API.md](docs/API.md) for the API map and
[TRUSTED.md](TRUSTED.md) for what is not proven. Do not describe the project as "100% Lean": it is
Lean plus C shims plus system libraries.

## Setup (Ubuntu / Debian)

```bash
scripts/setup-ubuntu.sh             # apt packages, elan + the pinned toolchain, turbo-lean
scripts/setup-ubuntu.sh --check     # report what is missing, install nothing
scripts/setup-ubuntu.sh --contributor   # also Git >= 2.46 and bubblewrap, needed by `turbo-lean pr-verify`
```

With Nix: `nix develop`. Other distributions: install the packages listed in
`scripts/setup-ubuntu.sh` and run it with `--check`. No GPU or display is needed: Vulkan falls back
to Mesa lavapipe (`mesa-vulkan-drivers`), which the loader finds without `VK_ICD_FILENAMES`
(the ICD file is `lvp_icd.json` or `lvp_icd.x86_64.json` depending on the Mesa version).

On macOS: see the README's macOS section (Homebrew `freetype harfbuzz fontconfig pkgconf`, optional
`molten-vk`; `scripts/build.sh` works unchanged).

## Build and test

```bash
scripts/build.sh                          # libraries, proof shards, every executable
scripts/build.sh --no-specs lean-ui-render   # skip the proof shards (faster inner loop)
lean/.lake/build/bin/lean-ui-selftest     # CPU vs Vulkan readback, DMA-BUF import; "lean-ui self-test: ok"
LEANUI_REQUIRE_GPU=1 lean/.lake/build/bin/lean-ui-selftest   # fail instead of skipping when Vulkan is missing

# Mechanical gates (what CI and review run)
turbo-lean --json audit-spec --require-nonempty lean/LeanUI/Spec/*.lean   # "ok": true
python3 scripts/gen_turbo_lean_ffi.py --check      # every @[extern] is allow-listed in lean/turbo-lean.toml
python3 scripts/gen_leanui_shaders.py --check      # embedded SPIR-V matches the GLSL
wc -l c/*.c                                        # each .c file at most 220 lines
turbo-lean pr-verify --project-dir lean --base origin/main   # the contributor gate (see CONTRIBUTING.md);
                                                  # the default --base is HEAD, i.e. a no-op

# Inner loop on one declaration (sub-second)
turbo-lean check lean/LeanUI/Spec/LayoutSpec.lean --decl LeanUI.Spec.<name> --max-memory-mb 6144 --no-auto-worktree-link
```

Bound memory on small machines with `--max-memory-mb 6144` (8 GiB) after the subcommand (`build`, `check`,
`audit-spec` and `pr-verify` take it). In turbo-lean 0.1.0 only `check` accepts `-j/--jobs`; `build` does not.
Flags move between turbo-lean versions: run `turbo-lean <subcommand> --help` before using one.
Every Lake library builds with `warningAsError`: a change must produce 0 warnings.

## See what you built (no window needed)

```bash
lean/.lake/build/bin/lean-ui-render --list
lean/.lake/build/bin/lean-ui-render --scene todo --scale 2 --light --out /tmp/todo.png
lean/.lake/build/bin/lean-ui-render --scene todo --events "click:12,text:Buy milk" --out /tmp/todo.png
lean/.lake/build/bin/lean-ui-render --scene todo --dump-tree      # widget tree as JSON (with label text)
lean/.lake/build/bin/lean-ui-render --scene todo --dump-layout    # one JSON object: layout rects, hitRegions, focusOrder
lean/.lake/build/bin/example-counter --out /tmp/out               # initial and scripted states as PNGs
lean/.lake/build/bin/leanui-kit-goldens /tmp/kit                  # the 8 LeanUI.Kit goldens
lean/.lake/build/bin/orb-desktop-demo --headless-golden-all /tmp/goldens   # the 36 reference screens
python3 scripts/diff_goldens.py --ref <dir> --cand <dir> --min-ssim 0.985   # compare two PNG sets
```

If text is missing from a render, no font resolved: install `fonts-dejavu-core` and `fonts-ibm-plex`.
Committed screenshots must be recompressed losslessly first: `python3 scripts/optimize_png.py <png>...`
(the renderer writes uncompressed PNGs, about 4 MB at 1280x800).

## Write an app

Copy `lean/Examples/Counter.lean` to `lean/Examples/<Name>.lean` (every module under `lean/Examples/` is
built; no lakefile edit). An app is `State`, `update : State → Event → State` and
`view : Theme → State → WidgetNode`; wrap it with `Headless.Demo.ofApp`, list it in
`lean/Examples/Registry.lean`, run `scripts/build.sh`, then `lean-ui-render --scene <name> --out x.png`. Build blocks from `WidgetNode.box/rrect/text/icon/...`, the Kit
builders (`buildActionPill`, `buildSegmentedTabs`, `buildMetricBadge`, `buildStageTopbar`, `icon`)
and `measuredLabel [unshapedRun style "text"]` for text. Give interactive widgets ids with
`WidgetNode.focusable id` (or the `id` argument) so `click:<id>` and hit-testing can reach them.
Sizes are `SubPx` (1/64 px): write `pxToSub 12`. See [docs/API.md](docs/API.md).

## Layout of the repository

```text
lean/lakefile.lean        Lake targets: LeanUI (default), LeanUISpec, LeanUIRuntime, LeanUIDemo, LeanUIExamples
lean/lean-toolchain       leanprover/lean4:v4.37.1
lean/turbo-lean.toml      [ffi] allow-list, [project] excludes, copy of the root [verify] (generated; see CONTRIBUTING.md)
lean/LeanUI/Defs.lean     frozen core geometry, style, event and entity types
lean/LeanUI/Kernel.lean   proven kernels: flex, rounding, damage, hit-test, focus, atlas, scroll
lean/LeanUI/V2Defs.lean   proven damage tree, flex arena
lean/LeanUI/{Style,Layout,Scene}.lean   builders, flexbox driver, widget tree to draw list
lean/LeanUI/{Runtime,Wayland,Text,Vulkan*,FFI}.lean   native runtime, system-library bindings
lean/LeanUI/Headless.lean render a tree to PNG, JSON dumps, scripted events (used by lean-ui-render)
lean/LeanUI/Widgets/      VirtualList, RichText, CodeBlock, DiffViewer, MermaidSvg, Overlays, Composer, ...
lean/LeanUI/Kit/          AppShell, theme tokens, toolbar, sidebar, command palette, context menu, goldens
lean/LeanUI/Spec/         16 proof shards (Layout, Damage, SceneDamage, Focus, Atlas, Swapchain, EngineV2,
                          WidgetKit, Selection, PointerInput, ScrollReachability, ClusterCaret, FenwickHeight,
                          StagePartition, MutantSuite, MutantSuiteV2)
lean/Examples/            example apps, the scene registry, lean-ui-render and example-* mains
lean/LeanUIDemo/          the reference desktop shell (orb-desktop-demo)
c/                        9 C11 shims (at most 220 lines each) and their headers
shaders/                  GLSL; scripts/gen_leanui_shaders.py embeds the SPIR-V in lean/LeanUI/Shaders.lean
webview-host/, nix/       optional WPE WebKit host and Nix packages
scripts/                  setup, build, golden judge, benchmark, generators
docs/                     API.md, ROADMAP_V2.md, historical campaign records (docs/campaign)
```

## Rules

1. **Lean first, C only as call bridges.** No Rust, C++, Objective-C, Qt, GTK, Electron or WebKit in
   `lean-ui` itself (the optional `webview-host/` is the one place WPE WebKit appears, out of process).
   A C shim holds no protocol, layout or rendering logic, stays at most 220 lines, and builds with
   `-std=gnu11 -O2 -Wall -Wextra -Werror`. A new `@[extern]` goes in `lean/LeanUI/FFI.lean`, then run
   `python3 scripts/gen_turbo_lean_ffi.py` to refresh the allow-list; `FFI.lean` may contain bindings
   only. Anything new that is trusted without a proof goes in [TRUSTED.md](TRUSTED.md) in the same PR.
2. **Pure and exact.** Layout, scrolling, focus and damage use integers (`SubPx` 1/64 px, `scale120`),
   never floats. Keep them pure so they can be specified.
3. **Proof hygiene.** No `sorry`, `admit`, new `axiom`, `unsafe`, `implemented_by`, `native_decide`,
   linter suppression, or `set_option maxHeartbeats` / `maxRecDepth` increase. Only Lean's standard
   axioms. Never weaken or delete a specification, a theorem statement or a mutant witness to make a
   proof or a build pass.
4. **Specifications are plain Lean.** Write `def`, `structure` and `theorem` over the domain types in
   `lean/LeanUI/Spec/`, state observable behaviour (including "on error the state is unchanged"), keep
   the conjuncts independent, and pair each contract with a positive trace and a mutant that must
   fail. Do not prove `evalSpec := evalImpl` tautologies. A module that holds theorems may not declare a
   nested inductive or an `@[extern]` (the PR gate rejects both).
5. **Protected paths** (`turbo-lean.toml` `[verify] protected_paths`: `c/**`, `shaders/**`,
   `scripts/**`, `.github/**`, `lean/lakefile.lean`, `lean/lean-toolchain`, `lean/lake-manifest.json`,
   `lean/turbo-lean.toml`, `lean/LeanUI/Kernel.lean`, `lean/LeanUI/FFI.lean`, `lean/LeanUI/Spec/**`, `TRUSTED.md`, `turbo-lean.toml`) put a PR in the
   `tier:spec-or-tcb-delta` lane: say why in the PR body and include the 30-second Spec Brief from
   [CONTRIBUTING.md](CONTRIBUTING.md). Do not change a spec, the golden judge
   (`scripts/diff_goldens.py`) or the benchmark (`scripts/bench_desktop.sh`) inside a feature or
   performance PR.
6. **Measure before keeping an optimisation.** A cache or SIMD path must show non-zero hits on a real
   workload and improve frame time, memory or startup by at least 1 percent end to end, or be deleted.
   Benchmarks emit `(work_units, error_count)`; a run with `error_count != 0` proves nothing.
7. **Report numbers honestly.** State the device, driver and scale for any measurement (lavapipe is
   software Vulkan). Do not write claims the evidence in the repository does not back.

## Pull requests

One idea per PR, small diffs, prefer deleting code. Run the gates above before pushing. For a
rendering change, replay the scene through the CPU reference and the GPU path and link the golden
comparison (renderer, scale, device). For a layout or input change, record the affected interaction
in a consuming app. Mark agent-assisted reviews as such. [CONTRIBUTING.md](CONTRIBUTING.md) has the
PR lanes.
