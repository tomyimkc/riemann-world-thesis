# REPORT — Riemann-World™ Public Verification Package

**Author of record:** Kin Cheong Yim (嚴健鏘) · `tomyimkc` · Independent Researcher, Hong Kong · ORCID `0009-0005-9520-0033`
**Repository:** `tomyimkc/riemann-world-thesis` · **Release:** `v1.0.0` · **Date:** 2026-12-24
**DOI:** `10.5281/zenodo.25604108` *(version DOI; concept DOI `10.5281/zenodo.25603599`)*
**Companion reports:** `REPORT.zh-Hant.md` (繁體中文) · `REPORT.zh-Hans.md` (简体中文)

> This package publishes **proof, not product**. It contains the mathematics, a machine-checked proof slice, an independent verifier slice, benchmark summaries with their receipts and hashes, an evidence matrix, a failure showcase, and the licence and citation files. The production engine stays private.

---

## 1. What is here, and what is not

| What is here | What is deliberately not here |
| :-- | :-- |
| A seven-chapter monograph outline with equations, table and figure specifications (`paper/THESIS-OUTLINE.md`) | The production `riemann_world` Phases 1–15 source tree |
| A core Lean 4.36.0 proof slice with a one-command checker (`sample/`) | The native Sculta™ B-Rep compiler and its sharding rules |
| A stdlib-only verifier slice that re-checks the published equations (`verifier/`) | ComfyUI and video-DiT production orchestrators, checkpoints, datasets |
| An evidence matrix binding every claim to a receipt and a SHA-256 | Field captures, MCAP recordings, hardware telemetry |
| A failure showcase with falsification gates | Calibration registries and self-calibration pipelines |
| 29 receipt digests plus two source-tree digests | Internal hostnames, ports, SSH aliases, API keys |
| Licences, `.zenodo.json`, `CITATION.cff` | Any real-individual data; all actors are synthetic (`Actor A–G`, `S01–S07`) |

## 2. Verify in ten seconds

```sh
sh sample/check.sh                              # Lean 4.36.0 core-only proofs, zero sorry
sh sample-mathlib/check.sh                     # Mathlib v4.36.0 layer, 9 modules, zero sorry
python3 verifier/riemann_world_verifier.py     # independent re-implementation + receipt hash
python3 verifier/exr_aov_header_check.py --selftest
python3 verifier/validate_snapshot.py --selftest
python3 scripts/verify_artifacts.py             # checks SHA256SUMS against present receipts
```

The core Lean slice needs no Mathlib, no lake project and no download. The Mathlib layer needs its dependency cache: a first run requires `lake update && lake exe cache get` with network access and about 7 GB of disk, after which the check replays in roughly ten seconds. The Python tools need no network.

## 3. Headline results, with tiers

| Result | Value | Tier | Receipt |
| :-- | :-- | :-- | :-- |
| FP16 multi-chart positional error at 10 m | mean 1.9632 mm, RMS 1.2158 mm | hardware-benchmarked | `R-bench`, `R-bench2` |
| Raw BF16 ECEF error at the same distance | about 4.11 km | hardware-benchmarked | `R-bench`, `R-bench2` |
| Corridor roam | 60 m, 5 charts, 4 handoffs, 0 penetrations | hardware-benchmarked | `R-bench`, `R-bench2` |
| Zeta + log-prime diagonal sidelobe suppression | 4.99x (1.0000 to 0.2003) | hardware-benchmarked | `R-bench`, `R-bench2` |
| Cayley raw relative drift, 100 steps | 1.06e-5 to 1.63e-5 | hardware-benchmarked | `R-bench`, `R-bench2` |
| Huber scale-lock under injected corruption | 1.0673 mm (0.0219%) | hardware-benchmarked | `R-report`, `R-metric` |
| Horizon scale-breathing, 15 m to 5,000 m | 0.000000 mm | hardware-benchmarked | `R-report` |
| Sculta stage composition | z error 0.000191 mm, watertight, 0 non-manifold edges | hardware-benchmarked | `R-report` |
| Deterministic replay | coverage XOR 0 px, opacity p99 4.77e-7, camera delta 0.0 | hardware-benchmarked | `R-replay`, `R-replay2` |
| Cross-machine synthetic reproduction | Mac and Jetson CPU identical over 1,433,600 returns | hardware-benchmarked | `R-wheel` |
| Full candidate suite, current tree | **563 passed in 177.37 s**, exit 0, 0 collection errors | hardware-benchmarked | `R-recheck-20261224` |
| Lean proof slices | core-only: four theorem groups; Mathlib: nine modules, 207 theorems and 88 lemmas — both zero `sorry` | formally-proved | `sample/check.sh`, `sample-mathlib/check.sh` |
| Independent verifier slice | 5/5 checks pass; receipt hash `57df171f…8244` | hardware-benchmarked | `verifier/riemann_world_verifier.py` |

## 4. Corrections applied to the architecture description

The following statements in the working architecture description were **not supported by the receipts** and were corrected before drafting. Each correction is a deliberate credibility choice.

1. "Meter-scale raw BF16 ECEF jitter" — the measured error is about 4.11 km.
2. "Eliminates rational multi-scale resonance" — suppression is diagonal only (4.99x); axial sidelobes remain at 0.72–0.76.
3. "Zero energy blow-up" — measured drift is 1.06e-5 to 1.63e-5 over 100 steps, and a renormalisation step exists.
4. "100 dB revisit PSNR" — a cache-identity artifact; the meaningful figure is 34.48/34.49 dB at 180 degrees.
5. "4K multi-actor video" — no 4K receipt exists; the metric gate ran at 192x128.
6. "Sub-millimetre thin-wall fidelity" — the portal receipt leaves p99 at 733.95 mm and 2,226.875 mm on a synthetic exact-plane room.
7. "Seamless chart handoff" — qualified: 4 handoffs, clearance 1.41–1.60 m across two runs, and the handoff error is representation precision only.
8. Open-loop navigation — 27 penetrations before correction; not safe.
9. Field JT128 registration — unverified; two competing mounting estimates, neither promoted.
10. The 290-test receipt — historical; the current tree is certified by the 2026-12-24 run of 563 tests (`T-07`). An earlier claim that the receipt's modules were missing was wrong and is withdrawn (`T-06`).
11. Inventory — no `physics/` package and no `relight_sh3_palette.py` exist in either private tree; `hk_*` modules exist only in `PRIVATE-CORE`.
12. Pillar 5 — the validator timing, clean-plate parity, off-axis frustum measurement, stance slip, 96 Hz avoidance, clothoid and minimum-jerk kinematics, the 1,224.6 mm comparator, the colonnade collapse, EXP-02/03 and the Sim(3) A/B have **no located receipt** and are published as `candidate`.
13. "8x finer mantissa than bfloat16" — restated as an arithmetic property of the formats, not a measurement.

## 5. Known gaps that must be closed before publishing

1. **Closed — the fresh full-suite run is done.** The current candidate tree collected 563 items and passed in 177.37 s on 2026-12-24 with zero collection errors (`T-07`, `R-recheck-20261224`), and the log is hashed into `SHA256SUMS`. Re-run if the candidate changes. An earlier authoring claim that the tree could no longer import modules exercised by the 290-test receipt was wrong and is withdrawn (`T-06`).
2. **A version-controlled candidate tree.** `PRIVATE-CORE` is now at a clean commit `dcd9755` with no uncommitted modifications (`P-01` closed). `PRIVATE-PHASES13-15` is still not a git checkout (`P-02`): either make it one, or state the working-tree digest as the reference.
3. **Pillar-5 receipts or explicit `candidate` labels.** Twelve claims currently have no receipt (`U-01`..`U-10`, `U-13`, `U-14`). Supply paths, or leave them labelled.
4. **The Lean tier is recorded for both layers.** The formal rows in `EVIDENCE-TO-CLAIM-MATRIX.md` §3 are `formally-proved`: `F-01`..`F-08` verified by `sh sample/check.sh`, and `F-09`..`F-13` by `sh sample-mathlib/check.sh`, both `OK: 0 sorry`, exit 0. The scope limits in that section stand — in particular the three-dimensional contraction is not proved to be a C¹ diffeomorphism, and no entailment-cone, Log-Cholesky or ray-cone statement is formalised.
5. **The sanitisation audit.** Grep the whole public tree for absolute paths, hostnames, ports, SSH aliases, API keys, private dataset or model identifiers, and real individuals before the first public push.
6. **The precision table's column labels.** The two columns are different statistics — mean 3-D Euclidean error (1.9632 mm) and per-axis RMS (1.2158 mm, whose 3-D RMS is 2.1058 mm) — but the receipt's summary header drops the qualifiers its own code carries. Relabel Table 4.1 and add the 3-D RMS column (`EVIDENCE-TO-CLAIM-MATRIX.md` §4.1).
7. **A published formula was wrong.** The outer-branch Jacobian coefficient was published as `f'(r)/r − f(r)/r²`; the correct coefficient is `f'(r)/r² − f(r)/r³`. It has been corrected in the outline and `paper/main.tex`; the patent draft is held outside the academic package and is not part of it. The seam result is unaffected, because both coefficients vanish at `r = r0`. See `FAILURE-SHOWCASE.md` §22.

## 6. What is not claimed

- **Open-loop navigation is not safe navigation.** The benchmark records 27 penetrations before correction; the zero-penetration figure describes the post-correction state only (`FAILURE-SHOWCASE.md` §2).
- **No 4K multi-actor video receipt exists.** The metric gate ran at 192×128 (see §4).
- **Sub-millimetre thin-wall and arched-portal fidelity is not claimed.** The portal receipt leaves p99 at 733.95 mm and 2,226.875 mm on a synthetic exact-plane room (`U-12`, `N-11`).
- **Field JT128 registration is unverified.** Two competing mounting estimates exist and neither is promoted.
- **Pillar-5 claims without a located receipt stay `candidate`.** Twelve claims have no receipt (`U-01`–`U-10`, `U-13`, `U-14`).
- **Chart handoff is qualified.** Four handoffs with clearance 1.41–1.60 m across two runs; the handoff error is representation precision only.
- **No confidence interval is claimed** where the two independent benchmark runs differ.
- **The private production engine is not described or claimed.** Nothing in this package describes a deployed production system.

## 7. Licensing and citation

- Monograph, reports and documentation: **CC BY 4.0** (`LICENSE-THESIS.md`); attribution required. CC BY 4.0 grants no patent licence, and the trademarks Riemann-World™, Sculta™ and LRFM World Twin™ are reserved.
- Lean proofs and verifier scripts: **Evaluation & Non-Commercial Academic Attribution Licence** (`LICENSE-VERIFICATION-SAMPLE.md`), conditioned on citation.
- The patent draft, filing runbook, IP strategy and commercial licensing documents are held outside the academic package and are not part of it.
- **Never Apache-2.0, never MIT.**

Recommended citation:

```text
Yim, Kin Cheong (2026). Riemann-World™: A Multi-Chart Riemannian Digital Twin for
Planetary-to-Millimetre Geospatial Scenes. tomyimkc/riemann-world-thesis, v1.0.0.
DOI: 10.5281/zenodo.25604108 · ORCID: 0009-0005-9520-0033
```

## 8. Where to look next

| Question | File |
| :-- | :-- |
| What does the monograph claim, and how is it structured? | `paper/THESIS-OUTLINE.md` |
| Which receipt backs which number? | `EVIDENCE-TO-CLAIM-MATRIX.md` |
| What failed, what is unresolved, what is not claimed? | `FAILURE-SHOWCASE.md` |
| What is public and what is withheld? | `PUBLIC-VS-PRIVATE-PARTITION.md` |
| What is machine-checked, and what is not? | `TOOLCHAIN.md`, `sample/RiemannWorldProofs.lean` |
| What licence applies, and how do I cite it? | `LICENSE-THESIS.md`, `LICENSE-VERIFICATION-SAMPLE.md`, `CITATION.cff` |
| How were tools used, and who is accountable? | `docs/TOOL-DISCLOSURE.md`, `docs/LEIDEN-ALIGNMENT.md` |

The patent draft, filing runbook, IP strategy and commercial licensing documents are held outside the academic package and are not part of it.

---

*Nothing in this file is legal advice; patent, trademark and licensing questions are for review by qualified counsel. The human author of record is solely accountable for every claim in this package; no AI tool is an author or inventor.*
