#!/bin/sh
# Machine-check the Riemann-World Mathlib proof layer.
# Run from the repository root:
#   sh sample-mathlib/check.sh
#
# Requires Lean 4.36.0 (leanprover/lean4:v4.36.0) and the Mathlib v4.36.0
# dependency with its prebuilt cache under sample-mathlib/.lake/. No network
# access is used once the cache is present.

set -eu

DIR=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$DIR"

SRC="RiemannWorldMathlib.lean"
if [ ! -f "$SRC" ]; then
  echo "ERROR: $SRC not found." >&2
  exit 2
fi

ELAN_BIN="${HOME:-}/.elan/bin"
if [ -x "$ELAN_BIN/lake" ]; then
  PATH="$ELAN_BIN:$PATH"
  export PATH
fi

if ! command -v lake >/dev/null 2>&1; then
  echo "ERROR: lake not found (looked in \$HOME/.elan/bin and on PATH)." >&2
  exit 3
fi
LAKE=$(command -v lake)

echo "Toolchain: $(cat lean-toolchain 2>/dev/null || echo unknown)"
echo "Lean version: $("$LAKE" env lean --version)"

if [ ! -d ".lake/packages/mathlib" ]; then
  echo "ERROR: Mathlib package is absent from .lake/packages/mathlib." >&2
  echo "Run 'lake update && lake exe cache get' once with network access." >&2
  exit 3
fi
MATHLIB_TAG=$(git -C .lake/packages/mathlib describe --tags --exact-match 2>/dev/null || true)
MATHLIB_REV=$(git -C .lake/packages/mathlib rev-parse --short HEAD 2>/dev/null || echo unknown)
if [ -n "$MATHLIB_TAG" ]; then
  echo "Mathlib version: $MATHLIB_TAG ($MATHLIB_REV)"
else
  echo "Mathlib version: $MATHLIB_REV"
fi

FORBIDDEN='sorry|axiom|native_decide|partial|unsafe|implemented_by|admit'
for f in *.lean; do
  if grep -nE "$FORBIDDEN" "$f"; then
    echo "ERROR: forbidden token found in $f" >&2
    exit 4
  fi
done

"$LAKE" build

echo "OK: 0 sorry"
exit 0
