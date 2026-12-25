#!/bin/sh
# Gate 0 pre-flight for the Riemann-World public verification package.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).
# Patent, trademark (Riemann-World) and trade-secret rights reserved.
#
# Re-runs every invariant the package claims and fails loudly if any differs.
# Usage: sh scripts/gate0_reverify.sh [path-to-tectonic]
set -eu

TECTONIC_BIN=tectonic
if [ $# -ge 1 ]; then
  TECTONIC_BIN="$1"
fi

echo "=== [Gate 0.1] Core-only Lean 4.36.0 proof gate ==="
sh sample/check.sh

echo "=== [Gate 0.2] Mathlib v4.36.0 proof gate ==="
sh sample-mathlib/check.sh

echo "=== [Gate 0.3] Verifier receipts ==="
OUT_V1="$(python3 verifier/riemann_world_verifier.py)"
printf '%s\n' "$OUT_V1"
printf '%s\n' "$OUT_V1" | grep -q "57df171f"
printf '%s\n' "$OUT_V1" | grep -q "8244"

OUT_V2="$(python3 verifier/geodetic_ablation.py)"
printf '%s\n' "$OUT_V2"
printf '%s\n' "$OUT_V2" | grep -q "0b2702ab"
printf '%s\n' "$OUT_V2" | grep -q "9149"

OUT_V3="$(python3 verifier/plot_geodetic_ablation.py)"
printf '%s\n' "$OUT_V3"
printf '%s\n' "$OUT_V3" | grep -q "bb32f858c8ac0b16549c199c2142c2c02e6aa7509bbcd8efa433b3ed5ede6136"
FIG_HASH="$(shasum -a 256 paper/fig_2_1_geodetic_ablation.pdf | awk '{print $1}')"
echo "figure file sha256: $FIG_HASH"
[ "$FIG_HASH" = "bb32f858c8ac0b16549c199c2142c2c02e6aa7509bbcd8efa433b3ed5ede6136" ]

echo "=== [Gate 0.4] Private-artifact absence audit ==="
OUT_ART="$(python3 scripts/verify_artifacts.py)"
printf '%s\n' "$OUT_ART"
printf '%s\n' "$OUT_ART" | grep -q "29 listed"
printf '%s\n' "$OUT_ART" | grep -q "PASS"

echo "=== [Gate 0.5] Mechanical claim gate ==="
python3 scripts/check_claims.py

echo "=== [Gate 0.6] Sanitisation sweep ==="
P1="/Us""ers/"
P2="/Vol""umes/"
P3="local""host"
P4="127\.0\.0\.1"
P5="api""[_-]?key"
if grep -rnE "$P1|$P2|$P3|$P4|$P5" \
    --include='*.md' --include='*.tex' --include='*.py' --include='*.sh' \
    --include='*.json' --include='*.cff' --include='*.yaml' --include='*.yml' \
    --exclude-dir=.lake --exclude-dir=.git --exclude-dir=__pycache__ \
    . 2>/dev/null | grep -v 'check_claims.py' | head -5 | grep -q .; then
  echo "STOP: sanitisation sweep found a forbidden pattern (see above)." >&2
  exit 1
fi
echo "sanitisation sweep clean"

echo "=== [Gate 0.7] Tectonic PDF builds ==="
if ! command -v "$TECTONIC_BIN" >/dev/null 2>&1 && [ ! -x "$TECTONIC_BIN" ]; then
  echo "STOP: Tectonic binary not found ($TECTONIC_BIN). Do not run brew install tectonic." >&2
  exit 1
fi
(cd paper && "$TECTONIC_BIN" -X compile main.tex && mv main.pdf RiemannWorld-Monograph-EN.pdf)
(cd paper && "$TECTONIC_BIN" -X compile main-zh-Hant.tex && mv main-zh-Hant.pdf RiemannWorld-Preprint-ZH-TW.pdf)
(cd paper && "$TECTONIC_BIN" -X compile main-zh-Hans.tex && mv main-zh-Hans.pdf RiemannWorld-Preprint-ZH-CN.pdf)

echo "GATE 0 PASS: every invariant matches."
