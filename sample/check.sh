#!/bin/sh
# Machine-check the Riemann-World Lean proof slice.
# Run from the repository root:
#   sh sample/check.sh
#
# Requires Lean 4.36.0 (leanprover/lean4:v4.36.0). No network access is used.

set -eu

LEAN_VERSION="leanprover/lean4:v4.36.0"
SRC="sample/RiemannWorldProofs.lean"
ELAN="${HOME:-}/.elan/bin/elan"

if [ ! -f "$SRC" ]; then
  echo "ERROR: $SRC not found; run this script from the repository root." >&2
  exit 2
fi

USE_ELAN=no
if [ -n "${HOME:-}" ] && [ -x "$ELAN" ]; then
  if ! "$ELAN" toolchain list 2>/dev/null | grep -qF "$LEAN_VERSION"; then
    echo "ERROR: elan is installed but toolchain $LEAN_VERSION is missing." >&2
    echo "Install it first (installation may need network; this checker does not):" >&2
    echo "  elan toolchain install $LEAN_VERSION" >&2
    exit 3
  fi
  USE_ELAN=yes
elif command -v lean >/dev/null 2>&1; then
  echo "WARNING: elan not found at \$HOME/.elan/bin/elan; falling back to 'lean' on PATH." >&2
else
  echo "ERROR: neither elan (\$HOME/.elan/bin/elan) nor lean on PATH was found." >&2
  echo "Install Lean 4.36.0 ($LEAN_VERSION) and retry." >&2
  exit 3
fi

if [ "$USE_ELAN" = yes ]; then
  echo "Toolchain: $LEAN_VERSION (via elan)"
  echo "Lean version: $("$ELAN" run "$LEAN_VERSION" lean --version)"
  "$ELAN" run "$LEAN_VERSION" lean "$SRC"
else
  echo "Toolchain: lean on PATH (expected $LEAN_VERSION)"
  echo "Lean version: $(lean --version)"
  lean "$SRC"
fi

FORBIDDEN='sorry|axiom|native_decide|partial|unsafe|implemented_by|admit'
if grep -nE "$FORBIDDEN" "$SRC"; then
  echo "ERROR: forbidden token found in $SRC" >&2
  exit 4
fi

echo "OK: 0 sorry"
exit 0
