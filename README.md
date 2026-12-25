# Riemann-World™ — Public Verification Package

**Author of record:** Kin Cheong Yim (嚴健鏘) · `tomyimkc` · Independent Researcher, Hong Kong · ORCID [`0009-0005-9520-0033`](https://orcid.org/0009-0005-9520-0033)
**Release:** `v1.0.0` · **Date:** 2026-12-24 · **DOI:** `10.5281/zenodo.25604108` *(version DOI; concept DOI `10.5281/zenodo.25603599`)*

> This repository publishes **proof, not product**. It contains the mathematics, a machine-checked Lean 4 proof slice, an independent verifier slice, benchmark summaries bound to receipt hashes, an evidence matrix, a failure showcase, and the licence and citation files. The production engine stays private.

---

## Verify in ten seconds

```sh
sh sample/check.sh                              # core Lean 4.36.0, no Mathlib, zero sorry
sh sample-mathlib/check.sh                     # Mathlib v4.36.0 layer, 47 theorems, zero sorry
python3 verifier/riemann_world_verifier.py     # independent stdlib re-implementation + receipt hash
python3 verifier/exr_aov_header_check.py --selftest
python3 verifier/validate_snapshot.py --selftest
python3 scripts/verify_artifacts.py             # checks SHA256SUMS against present receipts
```

The first four need no network access, and the core Lean slice needs no `lake` project and no Mathlib download. The Mathlib layer needs its dependency cache: the first run requires `lake update && lake exe cache get` with network access and about 7 GB of disk, after which the check replays in roughly ten seconds.

## What is here, and what is not

| What is here | What is deliberately not here |
| :-- | :-- |
| Seven-chapter monograph outline with equations, table and figure specs (`paper/THESIS-OUTLINE.md`) | The production `riemann_world` Phases 1–15 source tree |
| Core Lean 4.36.0 proof slice and one-command checker (`sample/`) | The native Sculta™ B-Rep compiler and its sharding rules |
| Stdlib-only verifier slice re-checking the published equations (`verifier/`) | ComfyUI and video-DiT orchestrators, checkpoints, datasets |
| Evidence matrix binding every claim to a receipt and a SHA-256 | Field captures, MCAP recordings, hardware telemetry |
| Failure showcase with falsification gates | Calibration registries and self-calibration pipelines |
| 29 receipt digests plus two source-tree digests | Internal hostnames, ports, SSH aliases, API keys |
| Licences, `.zenodo.json`, `CITATION.cff` | Any real-individual data; all actors are synthetic (`Actor A–G`, `S01–S07`) |

## Repository layout

```text
riemann-world-thesis/
├── README.md
├── REPORT.md                      executive report (EN)
├── REPORT.zh-Hant.md              繁體中文
├── REPORT.zh-Hans.md              简体中文
├── EVIDENCE-TO-CLAIM-MATRIX.md    every claim → receipt → SHA-256 → tier
├── FAILURE-SHOWCASE.md            negative results and falsification gates
├── PUBLIC-VS-PRIVATE-PARTITION.md what is published and what is withheld
├── PREREGISTRATION.md             protocol, gates, statistical policy, deviations
├── preregistration/
│   ├── README.md                 rules for the twelve unevidenced claims
│   └── U-01.yaml … U-12.yaml     pre-registered experiments, none run
├── TOOLCHAIN.md                   what is and is not machine-checked
├── THIRD-PARTY-NOTICES.md         dependency notices
├── SHA256SUMS                     29 private-receipt digests
├── LICENSE-THESIS.md              CC BY 4.0 + patent/trademark reservation
├── LICENSE-VERIFICATION-SAMPLE.md evaluation-only, citation-conditioned
├── CITATION.cff
├── .zenodo.json
├── Makefile                     three-rung verification funnel
├── .gitignore
├── .github/
│   └── workflows/verify.yml     cross-architecture CI (arm64 + x86_64)
├── docs/
│   ├── index.md                   GitHub Pages home
│   ├── _config.yml
│   ├── LEIDEN-ALIGNMENT.md
│   ├── ZH-HANS-EDITION.md         how the Simplified Chinese edition was produced
│   ├── TOOL-DISCLOSURE.md
│   └── evidence-map.html        Rung 0, zero-CDN, written by make verify-rung0
├── paper/
│   ├── THESIS-OUTLINE.md          the seven chapters, specified
│   ├── main.tex                   manuscript source
│   ├── main-zh-Hant.tex           繁體中文 companion source (needs XeTeX + a CJK font)
│   ├── main-zh-Hans.tex           简体中文 companion source (needs XeTeX + a CJK font)
│   ├── references.bib             26 cited entries; every DOI resolved 2026-12-24
│   ├── fig_2_1_geodetic_ablation.pdf  Figure 2.1, written by verifier/plot_geodetic_ablation.py
│   ├── RiemannWorld-Monograph-EN.pdf
│   ├── RiemannWorld-Preprint-ZH-TW.pdf
│   └── RiemannWorld-Preprint-ZH-CN.pdf
├── sample/
│   ├── RiemannWorldProofs.lean    core Lean 4.36.0, zero sorry
│   └── check.sh
├── sample-mathlib/
│   ├── RiemannWorldMathlib.lean   Mathlib v4.36.0 layer, zero sorry
│   ├── RiemannWorldEncoding.lean  log-prime independence and axial floor
│   ├── RiemannWorldRadial3D.lean  C¹-not-C² diffeomorphism, corrected Jacobian
│   ├── RiemannWorldFrustum.lean    ROI depth invariance, shift-lens negative result
│   ├── RiemannWorldCayleyIter.lean SO(n) closure, backward-error bounds
│   ├── RiemannWorldCholesky.lean   log-Cholesky bijection, pushforward functoriality
│   ├── RiemannWorldSPDCurve.lean   affine-invariant curve, congruence equivariance
│   ├── RiemannWorldLorentz.lean     hyperboloid metric space, entailment-cone preorder
│   ├── RiemannWorldCFM.lean          CFM trajectory kinematics, componentwise
│   ├── check.sh
│   ├── lakefile.toml
│   ├── lake-manifest.json
│   ├── lean-toolchain
│   ├── .gitignore
│   └── README.md
├── verifier/
│   ├── README.md
│   ├── riemann_world_verifier.py
│   ├── claims_registry.json        machine-readable claim registry for the gate
│   ├── geodetic_ablation.py        four-way geodetic precision ablation
│   ├── plot_geodetic_ablation.py    writes Figure 2.1 from the M-46 receipt
│   ├── exr_aov_header_check.py
│   ├── validate_snapshot.py
│   └── world_state_snapshot.schema.json
└── scripts/
    ├── gate0_reverify.sh           one-command pre-flight over every invariant
    ├── check_claims.py             mechanical claim, receipt and sanitisation gate
    ├── convert_zh_hans.py          Traditional to Simplified source conversion
    ├── build_evidence_map_html.py  writes docs/evidence-map.html
    ├── extract_spec_crosswalk.py   verbatim Lean signatures for referee audit
    ├── merkle_private_core.py      zero-leak digest over the private trees
    ├── notarize_hashes.sh
    └── verify_artifacts.py
```

## Evidence discipline

Every claim carries one of four tiers — `formally-proved`, `hardware-benchmarked`, `visually-verified`, `candidate` — and an explicit scope boundary. Every `hardware-benchmarked` claim names a receipt whose SHA-256 is in `SHA256SUMS`. Two independent benchmark runs exist; where they differ, both values are published and **no confidence interval is claimed**.

Two structural caveats are stated up front rather than buried:

1. **Suite receipts are historical.** The 2026-12-15 receipt collected 290 items; the current tree collects 563 and passes (`T-07`). Counts from different runs are never comparable (`T-05`), and an earlier authoring claim that the tree had lost modules was wrong and is withdrawn (`T-06`).
2. **Both private trees are git checkouts** — `PRIVATE-CORE` at `dcd9755` and `PRIVATE-PHASES13-15` at `d7baa07`, clean working trees (`P-01` and `P-02` closed).

## Licensing

- Monograph, reports and documentation: **CC BY 4.0** (`LICENSE-THESIS.md`); attribution required. CC BY 4.0 grants no patent licence, and the trademarks Riemann-World™, Sculta™ and LRFM World Twin™ are reserved.
- Lean proofs and verifier scripts: **Evaluation & Non-Commercial Academic Attribution Licence** (`LICENSE-VERIFICATION-SAMPLE.md`), conditioned on citation.
- The patent draft, filing runbook, IP strategy and commercial licensing documents are held outside the academic package and are not part of it.
- **Never Apache-2.0, never MIT.**

## Citation

```text
Yim, Kin Cheong (2026). Riemann-World™: A Formally Verified Geometric Substrate and
Runtime Consistency Gate for 3D-Cached World Models. tomyimkc/riemann-world-thesis, v1.0.0.
DOI: 10.5281/zenodo.25604108 · ORCID: 0009-0005-9520-0033
```

## Before you publish

`REPORT.md` §5 lists the gaps that must be closed and `REPORT.md` §6 states what is not claimed.

## Status of this package

| Item | State at authoring time |
| :-- | :-- |
| Lean proof slice, core | **Verified** — `sh sample/check.sh` prints `OK: 0 sorry`, exit 0, core Lean 4.36.0, no Mathlib |
| Lean proof slice, Mathlib | **Verified** — `sh sample-mathlib/check.sh` prints `OK: 0 sorry`, exit 0; Mathlib v4.36.0, nine modules, 207 theorems and 88 lemmas, including the CFM trajectory kinematics, the hyperboloid metric space and entailment-cone preorder, the log-Cholesky bijection and the affine-invariant curve, SPD positivity, Cayley unitarity and backward-error bounds, log-prime ℚ-independence, the axial-floor identity, the C¹-not-C² diffeomorphism with the corrected Jacobian, and the frustum depth-invariance and shift-lens negative result |
| Verifier slice | **Verified** — 5/5 checks pass, deterministic receipt hash `57df171f…8244`; EXR and snapshot self-tests pass |
| Receipt digests | **Computed** — 29 receipts plus two source-tree digests |
| Pre-registered experiments | **Drafted, none run** — twelve manifests in `preregistration/`, one per unevidenced claim |
| Full candidate suite | **Re-run 2026-12-24** — 563 passed in 177.37 s, 0 collection errors, hashed into `SHA256SUMS` |
| Sanitisation scan | **Clean** — no absolute paths, hostnames, ports, keys or private identifiers |
| PDF deliverables | **Built** — `paper/RiemannWorld-Monograph-EN.pdf`, `paper/RiemannWorld-Preprint-ZH-TW.pdf` and `paper/RiemannWorld-Preprint-ZH-CN.pdf`, via tectonic 0.17.0 (XeTeX engine). The Chinese builds use the macOS system fonts `Songti TC` and `Songti SC`, so they are not reproducible on a machine without those fonts |
| DOI | **Minted** — `10.5281/zenodo.25604108` (version), `10.5281/zenodo.25603599` (concept) |
| Bibliography | **Incomplete** — `references.bib` asserts no DOIs and must be verified by the author |

---

*Nothing in this file is legal advice; patent, trademark and licensing questions are for review by qualified counsel. The human author of record is solely accountable for every claim in this package; no AI tool is an author or inventor.*
