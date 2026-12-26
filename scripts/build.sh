#!/usr/bin/env bash
# Build lean-ui: the Lean libraries, the proof shards and the executables.
#
#   scripts/build.sh                      # everything
#   scripts/build.sh lean-ui-selftest     # libraries + proof shards + the named executable(s)
#   scripts/build.sh --no-specs <exe>...  # skip the LeanUISpec proof shards (faster inner loop)
#
# Executables land in lean/.lake/build/bin/. Needs the toolchain from scripts/setup-ubuntu.sh.
# When `turbo-lean` is installed it builds the libraries (content-addressed, incremental);
# otherwise plain `lake build` does. Set LEANUI_NO_TURBO=1 to force Lake.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"

die() { echo "build.sh: $*" >&2; exit 1; }

DEFAULT_EXES=(lean-ui-selftest lean-ui-render example-counter example-todo example-dashboard
              orb-desktop-demo leanui-kit-goldens leanui-tokens)
SPECS=1
EXES=()
for a in "$@"; do
  case "$a" in
    --no-specs) SPECS=0 ;;
    -h|--help) sed -n '2,9p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit 0 ;;
    -*) die "unknown option $a" ;;
    *) EXES+=("$a") ;;
  esac
done
[ "${#EXES[@]}" -gt 0 ] || EXES=("${DEFAULT_EXES[@]}")

command -v lake >/dev/null 2>&1 || die "lake not found. Run scripts/setup-ubuntu.sh first (installs elan and the pinned Lean toolchain)."
command -v cc >/dev/null 2>&1 || die "no C compiler (cc). Run scripts/setup-ubuntu.sh first."
if [ "$(uname -s)" = Darwin ]; then
  # macOS: headless only (no Wayland); text libraries from Homebrew.
  pkg-config --exists freetype2 harfbuzz fontconfig 2>/dev/null \
    || die "missing freetype2 harfbuzz fontconfig. Run: brew install freetype harfbuzz fontconfig pkgconf"
  export LEANUI_TEXT_CFLAGS="${LEANUI_TEXT_CFLAGS:-$(pkg-config --cflags freetype2 harfbuzz fontconfig)}"
else
pkg-config --exists wayland-client xkbcommon freetype2 harfbuzz fontconfig 2>/dev/null \
  || die "missing development headers (wayland-client xkbcommon freetype2 harfbuzz fontconfig). Run scripts/setup-ubuntu.sh first."
fi

LIBS=(LeanUI LeanUIRuntime LeanUIExamples)
[ "$SPECS" = 1 ] && LIBS+=(LeanUISpec)

cd "$ROOT/lean"
echo "[build] libraries: ${LIBS[*]}"
if command -v turbo-lean >/dev/null 2>&1 && [ -z "${LEANUI_NO_TURBO:-}" ]; then
  turbo-lean --no-daemon --no-telemetry build "${LIBS[@]}" --project-dir . \
    || { echo "[build] turbo-lean did not finish (its output is above); running plain lake, whose messages are often clearer" >&2; lake build "${LIBS[@]}"; }
else
  lake build "${LIBS[@]}"
fi

echo "[build] executables: ${EXES[*]}"
lake build "${EXES[@]}"
for exe in "${EXES[@]}"; do
  [ -x ".lake/build/bin/$exe" ] || die "$exe was not produced"
  echo "[build]   -> lean/.lake/build/bin/$exe"
done
echo "[build] done"
