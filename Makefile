# Riemann-World public verification package.
# Copyright (c) 2026 Kin Cheong Yim. All rights reserved.
# Licensed under LICENSE-VERIFICATION-SAMPLE.md (Non-Commercial Evaluation).

PYTHON ?= python3
TECTONIC ?= tectonic

.PHONY: verify-rung0 verify-fast verify-full verify-replay pdf

# Rung 0: static zero-CDN HTML evidence map (docs/evidence-map.html)
verify-rung0:
	$(PYTHON) scripts/build_evidence_map_html.py

# Rung 1: fast gate, no Mathlib -- proof core, verifiers, artifact audit, claim gate
verify-fast: verify-rung0
	sh sample/check.sh
	$(PYTHON) verifier/riemann_world_verifier.py
	$(PYTHON) verifier/geodetic_ablation.py
	$(PYTHON) verifier/plot_geodetic_ablation.py
	$(PYTHON) scripts/verify_artifacts.py
	$(PYTHON) scripts/check_claims.py

# Rung 2: full gate -- Rung 1 plus the Mathlib layer and the statement crosswalk
verify-full: verify-fast
	sh sample-mathlib/check.sh
	$(PYTHON) scripts/extract_spec_crosswalk.py

# Optional deep check: independent kernel replay of both proof layers through leanchecker.
# Not part of verify-fast, verify-full or CI: the Mathlib replay re-checks every transitive
# Mathlib import and takes about 24 minutes. The core-only layer replays in seconds.
verify-replay:
	$(PYTHON) scripts/replay_check.py

# PDFs (needs a Tectonic binary; override TECTONIC= if it is not on PATH)
pdf:
	cd paper && $(TECTONIC) -X compile main.tex && mv main.pdf RiemannWorld-Monograph-EN.pdf
	cd paper && $(TECTONIC) -X compile main-zh-Hant.tex && mv main-zh-Hant.pdf RiemannWorld-Preprint-ZH-TW.pdf
	cd paper && $(TECTONIC) -X compile main-zh-Hans.tex && mv main-zh-Hans.pdf RiemannWorld-Preprint-ZH-CN.pdf
