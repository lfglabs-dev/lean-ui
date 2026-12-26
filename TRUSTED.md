# Trusted code

Everything `lean-ui` trusts without a Lean proof is listed here. A property of the compiled binary,
of a screenshot or of a benchmark is only as strong as this list. Add an entry in the same change
that adds trusted code.

Each entry names its files with their line counts (`wc -l`, so they are easy to re-check), then:

- **Does:** what the code does.
- **Trusted:** what a reader takes on trust beyond the Lean 4 kernel.
- **Not tested:** the known gaps.

What the proofs themselves cover is in [README.md](README.md#what-is-proven-and-what-is-not).
The short version: theorems about the small kernels in `Kernel.lean` and `V2Defs.lean` (plus a few
self-contained modules), not about the ~24,700 other lines of layout driver, widgets, text, Wayland
and Vulkan code that calls them.

## What is not used

No Lean source in `lean/` uses `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `csimp` or
`native_decide` (a few comments mention them). The only axioms the specs use are Lean's `propext`,
`Classical.choice` and `Quot.sound`.

## Trusted by every Lean program

The Lean 4 (`v4.37.1`) kernel, elaborator, compiler and runtime (`lean.h`, `libleanshared`), the
`clang`/`lld` that Lean bundles, the C compiler that builds the shims, the operating system and the
CPU.

## C11 leaf shims (`c/`)

Nine files, each at most 220 lines, built with `-std=gnu11 -O2 -Wall -Wextra -Werror -fPIC`
(the Vulkan shim also with `-ffp-contract=off`). They hold no protocol, layout or rendering logic:
Lean builds every request as bytes and decodes every reply. All 59 `@[extern]` bindings are in
`lean/LeanUI/FFI.lean` and pinned in `lean/turbo-lean.toml`; `scripts/gen_turbo_lean_ffi.py --check`
fails when a binding is added without being listed, or when `FFI.lean` holds anything but bindings
(comment-aware lexing, then an allow-list of whole statements). `FFI.lean` is skipped by the
`pr-verify` statement gate, so it is also a protected path: any edit needs `tier:spec-or-tcb-delta` review.
The header `c/lean_ui.h` (192 lines) is the frozen ABI; its only logic is a raw `memfd_create`
syscall wrapper, needed because Lean's bundled link sysroot has an older libc without the symbol,
and on other systems an unlinked `mkstemp` file in its place.

### macOS window

`c/lean_ui_cocoa.c`, 216 lines; `c/lean_ui_wayland_stub.c`, 35 lines

- **Does:** Opens an `NSWindow` through the Objective-C runtime from C (`objc_msgSend`, no
  Objective-C source), copies the raw fields of each `NSEvent` into records that
  `lean/LeanUI/Cocoa.lean` translates, shows CPU frames as `CGImage` layer contents, and installs
  the `CAMetalLayer` that `VK_EXT_metal_surface` renders into. A static constructor sets
  `LEAN_MAIN_USE_THREAD=0` (unless already set) so Lean's `main` runs on the main thread, which
  AppKit requires. On macOS, `lean_ui_wayland_stub.c` replaces `lean_ui_wayland.c`: every Wayland
  entry point fails with an IO error, interface descriptors are null handles headless code never
  uses, and the shared-memory file comes from `lean_ui.h`. Elsewhere `lean_ui_cocoa.c` compiles to
  error stubs.
- **Trusted:** AppKit, Core Animation, Core Graphics and the Objective-C runtime; that every
  `objc_msgSend` cast matches the method's real signature (including `objc_msgSend_stret` for
  `NSRect` on x86_64); that only the main thread calls the shim.
- **Not tested:** CI has no macOS runner. Windows, input, resizing and the Metal layer were checked
  by hand on one Intel Mac (macOS 15, AMD Radeon Pro 5500M). Apple silicon is untested.

### Wayland and keyboard

`c/lean_ui_wayland.c`, 219 lines

- **Does:** Connects to `$WAYLAND_DISPLAY` through `libwayland-client`, builds `wl_interface`
  descriptions for extension protocols from bytes, marshals requests, reads events with
  `wl_display_prepare_read`, wraps `libxkbcommon` (keymap, modifiers, compose, key to UTF-8), and
  writes a `memfd` buffer for `wl_shm`.
- **Trusted:** That `libwayland-client` and `libxkbcommon` behave per their documentation; that the
  byte layouts Lean writes (`lean_ui.h`) match what the shim reads; that exactly one thread calls it.
- **Not tested:** CI runs no compositor, so connecting, configuring, input and presenting a real
  window are exercised by hand only (README, Known limitations).

### Vulkan call bridge and CPU raster helpers

`c/lean_ui_vulkan.c`, 211 lines; `c/lean_ui_vk_bridge.c`, 206 lines

- **Does:** `dlopen`s `libvulkan.so.1` (on macOS the Vulkan loader, else MoltenVK), calls Vulkan entry points through 0 to 8 argument integer
  trampolines (Lean builds every Vulkan struct as bytes), allocates and copies raw memory, does
  bounds-checked strided staging and readback copies, duplicates and closes file descriptors, and
  reads DMA-BUF images under `DMA_BUF_IOCTL_SYNC`. `lean_ui_vulkan.c` also holds the CPU
  rasteriser's byte kernels (glyph blit, rectangle blend, row scroll, icon masks, box blur).
- **Trusted:** That Lean passes valid function pointers, struct layouts and addresses: the
  trampolines and `memRead`/`memWrite` cannot check them, so a wrong address is a crash or memory
  corruption, not a Lean error. That the platform ABI passes up to eight integer or pointer
  arguments in registers as assumed (x86_64 SysV and AArch64 AAPCS64). That the Vulkan driver is
  correct.
- **Not tested:** Hardware GPU drivers (CI runs Mesa lavapipe); 32-bit targets.

### Text

`c/lean_ui_text.c`, 219 lines

- **Does:** Resolves font patterns with Fontconfig, shapes UTF-8 with HarfBuzz and rasterises glyphs
  with FreeType into bytes the Lean glyph atlas stores.
- **Trusted:** FreeType, HarfBuzz and Fontconfig, including font selection (which file a pattern
  resolves to depends on the machine's fonts) and the shaping result. Text direction and script come
  from `hb_buffer_guess_segment_properties`; there is no bidirectional reordering (README, Known
  limitations).
- **Not tested:** Right-to-left and mixed-direction text (unsupported); the output changes with the
  fonts installed on the machine, and CI installs DejaVu only.

### Embedded browser pane (optional)

`c/lean_ui_webview.c`, 219 lines; `c/lean_ui_webview_ipc.c`, 151 lines;
`c/lean_ui_webview_spawn.c`, 114 lines; headers `lean_ui_webview_ipc.h` (73) and
`lean_ui_webview_proto.h` (86)

- **Does:** Starts and talks to the out-of-process WPE WebKit host (`webview-host/`) over a
  `SOCK_SEQPACKET` socket, and receives DMA-BUF frames. Without the host installed it is a
  deterministic software stand-in. Apps that never create a web view never reach this code.
- **Trusted:** The host process, WPE WebKit and the wire protocol in `lean_ui_webview_proto.h`.
- **Not tested:** CI does not build or run the real host.

## Out-of-process host (optional)

`webview-host/`, 3,251 lines of C (11 `.c` and 2 `.h` files, not subject to the 220-line cap)

- **Does:** Runs WPE WebKit and exports its frames and input over the protocol above.
- **Trusted:** All of it. It is C, it parses untrusted web content through WPE WebKit, and nothing
  in it is proved. It is built only by the Nix package `leanui-webview-host` and is not needed for
  `lean-ui-selftest`, the examples or the goldens.
- **Not tested:** Hardening of the process boundary beyond what the protocol checks.

## Shaders

`shaders/scene_sdf.glsl`, 260 lines; `shaders/blur_box.comp.glsl`, 53 lines; embedded as SPIR-V in
`lean/LeanUI/Shaders.lean`, 614 lines (77 KB, generated)

- **Does:** The instanced 2D SDF pipeline (rounded rectangles, borders, shadows, clips, glyphs,
  images) and a box blur. `scripts/gen_leanui_shaders.py --check` verifies that the embedded SPIR-V
  was generated from the current GLSL (source hashes), is well-formed Vulkan 1.3 SPIR-V, and, when
  `glslangValidator` is installed, that the GLSL compiles (byte-for-byte when the glslang version
  matches the generator's).
- **Trusted:** `glslang`, the Vulkan driver's compiler and the GPU. Nothing proves the shader
  output. It is compared to the CPU reference rasteriser on 36 screens by
  `scripts/diff_goldens.py` (`min SSIM = 0.999982` on Mesa lavapipe, see README); that is a
  measurement, not a theorem.
- **Not tested:** Hardware GPUs in CI.

## CPU reference rasteriser

`lean/LeanUI/Vulkan.lean`

- **Does:** Rasterises a `Scene` on the CPU. It is the oracle the GPU path is compared to, and the
  fallback when no Vulkan device exists.
- **Trusted:** That it is right. It is ordinary Lean code with no theorems about its output.
- **Not tested:** Pixel-exact agreement with any GPU (only SSIM at least `0.985` is required).

## Vulkan retained redraw

`lean/LeanUI/VulkanPipeline.lean` (1733 lines) and
`lean/LeanUI/VulkanSwapchain.lean` (695 lines)

- **Does:** Compares ordered draw lists, clears and replays a bounded area in a
  device image, then copies the whole image to the acquired swapchain image.
- **Trusted:** The changed spans cover every changed output pixel. This relies
  on conservative primitive bounds, stable clip state, reported atlas uploads,
  independent shadow masks, correct scissor and render area encoding, and the
  previous successful frame surviving in the same backing image. Image draws,
  layers and backdrop filters disable reuse. The pixel model does not verify
  the detector, resource lifetime, synchronization or compiled shader behavior.
- **Not tested:** Every driver, device-loss timing and possible surface format.

## `partial def`

Six definitions are `partial` (no termination proof, so Lean assumes totality for them):
`compress`, `ws`, `stringBody`, `digits`, `value` in `lean/LeanUI/Json.lean` (JSON writer and
parser used by the web view bridge), and `shapeKitWidgetTree` in `lean/LeanUI/Kit/Shaper.lean`
(recursion over the widget tree). None is reached by a theorem.

- **Trusted:** That they terminate on the inputs the program gives them. The JSON parser reads
  messages from the web view host, so it is exposed to that host's output.

## Live frame diagnostics

`lean/LeanUI/FrameStats.lean` (77 lines) and probes in Runtime, Kit and Vulkan.

- **Does** — emits opt-in host timings and reads current and legacy samples.
- **Trusted** — Lean's monotonic clock, Linux LP64 POSIX `clock()` via the existing
  native call bridge, and placement of timing boundaries in the single-owner loop.
- **Not tested** — clock failure and wraparound, or correspondence to physical scanout.

## System libraries and drivers

`libwayland-client`, `libxkbcommon`, `libfreetype`, `libharfbuzz`, `libfontconfig`,
`libvulkan.so.1`, the Vulkan ICD (Mesa, or a GPU vendor's driver), the compositor and the kernel.
They are linked or `dlopen`ed at run time; nothing pins their versions. See `scripts/setup-ubuntu.sh`
for the Ubuntu packages.

Lean links with its own clang and an old glibc sysroot, which declares fewer symbols than these
libraries use, so `lean/lakefile.lean` passes `-Wl,--allow-shlib-undefined` and names the system library
directories with `-Wl,-L`. The consequence: a symbol that is missing from the installed libraries
surfaces as a failure when the program starts (or when it first calls that function), not as a link
error. CI renders the examples, which exercises Vulkan, FreeType, HarfBuzz and Fontconfig; it never
connects to a compositor, so the live Wayland and xkbcommon calls are not exercised there.

## Proof tooling

`turbo-lean audit-spec` and `turbo-lean pr-verify` decide whether the specs are "tight" and whether a
PR changed a statement. Their verdicts are only as good as their heuristics: in the audit of the 305
specs on the current tree, 304 negative witnesses and 212 positive witnesses are labelled
`heuristic_unverified_*`, and one negative witness is `eval_refuted_postcondition`. The kernel
checks every theorem; the audit is a review aid, not a proof that the statements say the right thing.
