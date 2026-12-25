import LeanUI.Kit.Theme
import LeanUI.Kit.Icons
import LeanUI.Kit.Selection
import LeanUI.Kit.ContextMenu
import LeanUI.Kit.CommandPalette
import LeanUI.Kit.Toolbar
import LeanUI.Kit.SidebarTree
import LeanUI.Kit.Media
import LeanUI.Kit.AppShell
import LeanUI.Kit.ShellController
/-!
# LeanUI.Kit ("OrbKit") — Opinionated Verified Desktop Application Framework on top of LeanUI

Re-exports all `LeanUI.Kit.*` modules:
- `LeanUI.Kit.Theme`: Operational, Editorial, and Darkroom `ui-style` presets, 3-font triad
  (`IBM Plex Sans`, `Michelangelus`, `Lilex` `tnum`/`calt`), HarfBuzz centering, XDG Portal sync,
  and `emitTokensJson`.
- `LeanUI.Kit.Icons`: Unified `[0..160]` supersampled symmetric vector icon registry.
- `LeanUI.Kit.Selection`: Verified 1D/2D multi-selection reducer (`SelectionSpec.lean`).
- `LeanUI.Kit.ContextMenu`: Clamped 3-level cascading context menus adaptive to Dark & Light.
- `LeanUI.Kit.CommandPalette`: `560px` `Cmd+K` / `Cmd+Shift+F` quick-jump overlay with IME preedit.
- `LeanUI.Kit.Toolbar`: Aligned `35px` stage header, segmented tabs, and HarfBuzz-centered pills.
- `LeanUI.Kit.SidebarTree`: Frosted `220px` sidebar with curved rails, spinners, pills & inline rename.
- `LeanUI.Kit.Media`: 2-tier LRU `ImageBank`, directional prefetch, and `VirtualMasonryGrid`.
- `LeanUI.Kit.AppShell`: Resizable `160..420px` shell, `1.65x`/`3.5x` scroll physics, and scene composer.
- `LeanUI.Kit.ShellController`: Overlay hit-mask, monotonic shell clock, and zero-idle frames
  (`ShellControllerSpec.lean`).
-/
