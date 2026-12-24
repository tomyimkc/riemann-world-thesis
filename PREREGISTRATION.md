# PREREGISTRATION — Riemann-World™ Evaluation Protocol

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID `0009-0005-9520-0033`
**Repository:** `tomyimkc/riemann-world-thesis` · **Release:** `v1.0.0` · **Date:** 2026-12-24

> This file fixes the evaluation protocol, the statistical policy and the falsification gates **before** the numbers are read as claims. It exists so a reviewer can tell the difference between a result and a post-hoc rationalisation. Where the protocol was deviated from, the deviation is logged in §7.

---

## 1. What is pre-registered

1. The set of benchmark quantities and their gates (§4).
2. The statistical policy (§3).
3. The falsification gates (§5).
4. The non-claims (§6).
5. The evidence-tier rule: a claim is tiered only as high as its receipt supports.

## 2. Environment recorded by the receipts

| Item | Value | Source |
| :-- | :-- | :-- |
| Platform | darwin (macOS) | `R-recheck`, `R-latency` |
| Python | 3.12.13 | `R-recheck` |
| Test runner | pytest 9.2.0, pluggy 1.7.0 | `R-recheck` |
| Plugins, 290-test run | `anyio-4.16.0` | `R-recheck` |
| Plugins, 348- and 543-test runs | `anyio` + `asyncio-1.5.0`, with Thor site-packages appended | `R-suite348`, `R-suite543` |
| Deep-learning framework | PyTorch — **version not recorded in any receipt**; the receipts show only a `torch.jit.script` deprecation warning | `R-bench`, `R-recheck` |
| Accelerators exercised | Apple Silicon `mps` (dtype-fallback and fisheye/3DGUT tests), Metal raster path, and a Jetson CPU for the cross-machine reproduction | `R-recheck`, `R-metal`, `R-metalbench`, `R-wheel` |
| Native CAD backend | `sculta_server` | `R-report` |

**Honest gap.** The receipts do not record the PyTorch version, the exact Apple Silicon part, or the Jetson part number. Any table claiming an exact hardware SKU would be unsupported. The dtype discipline is recorded instead: FP64 for SPD eigendecomposition and Cholesky on CPU and CUDA, with an automatic FP32 fallback on `mps`, and float16 storage inside the contracted chart.

## 3. Statistical policy

1. **Two independent benchmark runs exist** (`R-bench`, `R-bench2`). Where they differ, both values are published as a range.
2. **No confidence interval is claimed anywhere.** A two-run sample cannot support one.
3. Quantities are classified as **deterministic** (bit-identical across runs) or **stochastic** (varying). Measured classification:
   - Deterministic: planetary precision table, aliasing sidelobes, 0-degree pan revisit.
   - Stochastic: corridor clearance, geodesic cost ratio, local FP16 RMS, SE(3) orthogonality residuals, Cayley drift, renormalised energy, 180-degree consolidated PSNR.
4. **No run is discarded.** The first complete suite run failed two latency tests under host contention; it is reported, not dropped (§7).
5. A receipt is a point-in-time record. It never certifies a tree it was not produced from.

## 4. Pre-registered quantities and gates

| Quantity | Gate | Receipt | Status at authoring |
| :-- | :-- | :-- | :-- |
| Multi-chart FP16 positional RMS at 10 m | < 2.0 mm | `R-bench`, `R-bench2` | 1.2158 mm |
| Corridor local FP16 coordinate RMS | < 2.0 mm | `R-bench`, `R-bench2` | 1.1556 / 1.1575 mm |
| Corridor penetrations after correction | 0 | `R-bench`, `R-bench2` | 0 |
| Zeta + log-prime diagonal peak sidelobe | below power-of-two Fourier baseline | `R-bench`, `R-bench2` | 0.2003 vs 1.0000 |
| Pinhole back-projection dimension error | < 2.0% | `R-metric`, `R-report` | 0.8333% |
| Horizon scale-breathing, 15 m to 5,000 m | 0.000 mm | `R-report` | 0.000000 mm |
| Huber scale-lock target error | < 5.0 mm | `R-report`, `R-metric` | 1.0673 mm |
| 32-bit EXR AOV round-trip | 0.0 absolute error | `R-report` | 0.0 |
| ComfyUI workflow validity | 6/6 | `R-report` | 6/6 |
| 360-degree blind-spot Huber anchor MAE | < 2.0 mm | `R-report` | 0.2924 mm |
| Sculta stage z error | < 1.0 mm | `R-report` | 0.000191 mm |
| Sculta stage non-manifold edges | 0 | `R-report` | 0 |
| Dirichlet harmonic 1024x1024 latency | < 60 ms on CPU and `mps` | `R-latency` | gate asserted by the test |
| Replay coverage XOR | 0 pixels | `R-replay`, `R-replay2` | 0 |

**Gate semantics.** A gate is a pass/fail threshold asserted by a test or a report. It is not a distributional claim: no gate here is backed by a measured distribution or a confidence interval.

## 5. Falsification gates

Each pillar carries a pre-registered observation that would falsify its central claim. Full table in `FAILURE-SHOWCASE.md` §20. Summary:

| Pillar | Falsifier |
| :-- | :-- |
| 1 | A fresh run reporting multi-chart RMS above 2.0 mm at 10 m, or a handoff that loses coverage. |
| 2 | A receipted case where the pushed-forward covariance fails a Cholesky test for full-rank `J`. |
| 3 | A step where the Cayley update changes the norm beyond float64 rounding, or axial sidelobes rising above the diagonal peak. |
| 4 | A stage receipt with non-manifold edges above 0 or z error above 1 mm. |
| 5 | A pinned target error above the 5 mm gate under the same injected corruption. |
| all | A fresh full-suite run that fails, or a receipt whose exercised modules are absent from the published tree. |

## 6. Pre-registered non-claims

`N-01` no newly pretrained base text-to-video foundation model · `N-02` no production factor-graph LiDAR-inertial SLAM replacement · `N-03` no trimmed parametric or NURBS CAD kernel · `N-04` no native MLX diffusion inference · `N-05` no deployed Isaac Sim integration · `N-06` no device driver · `N-07` open-loop navigation is not safe · `N-08` field sensor registration is unverified · `N-09` the 290-test receipt is historical and must not be quoted as the current suite size · `N-10` no 4K evidence · `N-11` no real-disocclusion portal performance · `N-12` the bridge fixture establishes neither sensor precision nor motion performance.

## 7. Deviation log

| Deviation | Why | Effect |
| :-- | :-- | :-- |
| Two latency tests failed on the first complete run; an isolated rerun was used for the gate | Host contention during the first run | Both receipts are published (`R-fullsuite`, `R-latency`); the gate rests on the isolated rerun, and this is stated wherever the gate is quoted. |
| Suite receipts show different collected counts across runs (290, 348, 543, then 563) | The candidate tree grew and the plugin configuration changed between runs | The counts are never summed or presented as a single suite size (`T-05`). |
| The replay covers geometry nodes 1–4 against a frozen job | The full diffusion run belongs to an earlier configuration | `M-27` is scoped accordingly. |
| Several Pillar-5 quantities have no receipt | No receipt was located in either private tree | They are published as `candidate` and excluded from claim limitations (`U-01`..`U-10`, `U-13`, `U-14`). |

## 8. Reproducibility conditions

- The offline suite requires **no field captures, no external downloads and no hardware installs**.
- Some cases explicitly require a Python fallback path; the native Sculta service is separate and is not exercised by the offline suite.
- `sh sample/check.sh` and the `verifier/` scripts require no network access.
- The verifier slice is an independent re-implementation of the published equations. It is **not** the production engine and does not reproduce the private benchmark receipts.

## 9. What must happen before publication

1. ~~A fresh full-suite run~~ — **done**: 563 passed in 177.37 s on 2026-12-24, hashed into `SHA256SUMS` (`T-07`). Re-run if the candidate changes.
2. A re-run of `sh sample/check.sh` on the published proof file, confirming that the recorded `OK: 0 sorry` output still holds. The formal rows in `EVIDENCE-TO-CLAIM-MATRIX.md` §3 are already `formally-proved`.
3. A sanitisation grep over the whole public tree.
4. Either Pillar-5 receipts, or the `candidate` labels left in place.

---

*Pre-registration record of the academic package. Nothing in this file is legal advice.*
