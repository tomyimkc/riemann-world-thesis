# Failure Showcase — Riemann-World™

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID `0009-0005-9520-0033`
**Repository:** `tomyimkc/riemann-world-thesis` · **Release:** `v1.0.0` · **Date:** 2026-12-24

> Negative results are first-class contributions here. This ledger records what broke, what remains unresolved, what was corrected after measurement, and what the system does not do. Every entry points at a receipt in `EVIDENCE-TO-CLAIM-MATRIX.md` §2.4. A reader who finds an unlisted failure is invited to open an issue: the ledger is meant to be incomplete in the author's favour only by omission, never by concealment.

---

## 1. Two latency tests failed on the first complete run

The first complete suite run failed two latency tests while the host was under contention. Both passed **unchanged** on an isolated rerun (2 passed in 2.33 s). Receipts: `R-fullsuite`, `R-latency`; claim `T-04`.

**Why it is listed.** A rerun that passes is not the same as a test that never failed. The failure is disclosed because the isolated rerun is the only evidence that the gate holds, and because a reader should know the gate is sensitive to host load.

## 2. Open-loop navigation collides with walls

The autonomous drift benchmark records **27 open-loop penetrations**, then 94 corrections totalling 13.951 m, after which penetrations are 0 and the minimum SDF distance is 0.1510 m. Receipts: `R-bench`, `R-bench2`; claim `M-15`.

**Non-claim `N-07`.** Open-loop navigation is not safe navigation. The zero-penetration figure describes the **post-correction** state only. The private candidate's own README states that its open-loop wall collisions must not be represented as safe navigation, and that the physics test still needs corrective interventions.

## 3. The portal tail error is unresolved

The fixed-mask portal experiment improves the mean and the near-tail but not the far tail:

| Pair | Baseline MAE | Refined MAE | Baseline p99 | Refined p99 |
| :-- | --: | --: | --: | --: |
| 1 | 678.464 mm | 15.908 mm | 1,033.385 mm | 733.951 mm |
| 2 | 273.498 mm | 104.747 mm | 2,226.875 mm | 2,226.875 mm |

Receipt `R-portal`; claim `M-30`.

**Why it is listed.** A mean improvement from 678 mm to 16 mm reads as a solved problem. It is not: p99 stays at 0.73 m and 2.23 m, and in the second pair the refined p95 (1,128.130 mm) is barely better than the baseline p95 (1,182.260 mm). The fixture is a synthetic room with exact planes, so the mean result does not establish performance on real disocclusions. Thin-wall and arched-portal fidelity is therefore **not claimed** (`U-12`, `N-11`).

## 4. Positional-encoding suppression is diagonal only

The zeta-zero plus log-prime encoding suppresses the **diagonal** far-field peak sidelobe from 1.0000 to 0.2003 (4.99x) and the mean from 0.1551 to 0.0464. The **axial** peaks remain high: 0.7587 (zeta), 0.7244 (log), 0.7289 (log-RMS). Receipts `R-bench`, `R-bench2`; claims `M-11`, `M-12`.

**Correction applied.** Any phrasing of the form "eliminates rational multi-scale resonance" is wrong. The correct statement is: diagonal far-field sidelobe suppression of 4.99x with axial sidelobes remaining at 0.72–0.76.

## 5. The Cayley step drifts in finite precision, and a renormalisation step exists

Exact norm conservation is a theorem (`F-05`, tier pending), not a measurement. The measurement shows raw relative drift of 1.06096e-5 and 1.62721e-5 over 100 steps, and a **renormalised** visual energy moving from 4.00132 to 3.99993 (max drift 0.007011) and from 3.99962 to 4.00088 (max drift 0.004549). Receipts `R-bench`, `R-bench2`; claims `M-13`, `M-14`.

**Correction applied.** "Zero energy blow-up" is replaced by: no blow-up observed; relative drift 1.06e-5 to 1.63e-5 over 100 steps in the measured configuration; a renormalisation step is present and its effect is reported.

## 6. The 100 dB revisit PSNR is a cache artifact

The 0-degree revisit reports RGB PSNR 100.00 dB and depth RMSE 0.0000 m. Receipts `R-bench`, `R-bench2`; claim `M-16`.

**Why it is listed.** A PSNR of 100 dB is not a reconstruction result; it is what a byte-identical cached frame produces. The meaningful permanence figure is the 180-degree consolidated PSNR of 34.48 dB and 34.49 dB, with cache opacity rising from 0.000 to 0.875 and Gaussians from 295 to 1,818 (`M-17`). Publishing the 100 dB figure without this note would be misleading.

## 7. Single-chart FP16 collapses outside the workspace radius

At 1 km a single chart reports 11,894.9075 mm and at 50 km 24,399,302.2017 mm, while the multi-chart atlas holds 1.9632 mm mean and 1.2158 mm RMS at the same distances. Raw BF16 ECEF errs by about 4.11 km even at 0.5 m. Receipts `R-bench`, `R-bench2`; claims `M-01`..`M-04`.

**Correction applied.** The architecture description's "meter-scale raw BF16 ECEF jitter" understates the failure by three orders of magnitude. The measured magnitude is published instead.

## 8. Run-to-run variance is real and is published as a range

Two independent benchmark runs disagree:

| Quantity | Run A | Run B |
| :-- | --: | --: |
| Corridor minimum SDF clearance | 1.6000 m | 1.4085 m |
| Geodesic versus straight cost ratio | 129.83x | 145.03x |
| Local FP16 coordinate RMS | 1.1556 mm | 1.1575 mm |
| SE(3)² max abs(det R − 1) | 2.38e-7 | 3.58e-7 |
| Cayley raw relative drift | 1.06096e-5 | 1.62721e-5 |
| 180-degree consolidated PSNR | 34.48 dB | 34.49 dB |

**Why it is listed.** With two runs, no confidence interval is defensible. Ranges are published and no interval is claimed. The deterministic quantities (planetary precision, aliasing, pan permanence at 0 degrees) are bit-identical across runs; the stochastic ones are not.

## 9. Sensor calibration is ambiguous and nothing was promoted

Two mounting estimates compete: recorded offsets put the aligned optical centre 91.67 mm forward, 23.69 mm right and 80.41 mm below the LiDAR; a direct-plate estimate gives 113.81 / 21.05 / 20.95 mm. On a different sweep subset the median residuals were 56.99 versus 46.30 mm, 6.90 versus 27.17 mm and 21.49 versus 20.63 mm. **The relative winner changes between subsets, and neither height was promoted to the field registry.** A shared rigid offset from the chassis remains invisible to a two-sensor relative fit. Stationary residuals across three recordings range from 6.91 mm to 530.83 mm median. Receipt `R-wheel`; claims `M-33`, `M-34`.

**Non-claim `N-08`.** Field registration is unverified. The real registry is empty and blocked.

## 10. The bridge fixture establishes neither sensor precision nor motion performance

The offline bridge test compares a rendered depth guide against an analytical room across 608,000 pixels on a **synthetic, noiseless, stationary** fixture: original integer-millimetre depth max 0.462 mm and RMS 0.06676 mm; default rounded projection and blend max 20.484 mm and RMS 0.38221 mm; optional pixel-centre fusion max 0.461 mm and RMS 0.06669 mm. The optional guide blended only 1,171 pixels (0.193%), so most of the improvement comes from preserving the original RGB-D samples. The estimated pose still contributes up to 1.963 mm of point displacement. Receipt `R-bridge`; claim `M-32`; non-claim `N-12`.

The receipt states further that there is no geographic registration and no measured PTP, and that the replay never creates a clock receipt.

## 11. Field status is a snapshot, not a validation

Offline LiDAR-inertial pose error is 10.63 mm / 0.517 deg over 41 poses, with alternative configurations at 12.84–13.38 mm and 0.733–0.818 deg. Receipts `R-bringup`, `R-thorlio`, `R-thorfixes`; claim `M-36`. A single telemetry snapshot records 11.246 V, LiDAR at 9.98 Hz, RGB at 14.96 Hz and zero JT128 UDP drops (`R-thorval`, `M-37`); a separate pre-offline reading of 10.975 V with brakes and E-stop engaged is historical (`R-wheel`).

The wheel-world receipt states that the synthetic turn's accuracy cannot select the true physical mount or certify the field clock, that short nearly stationary recordings cannot demonstrate a full moving reconstruction, and that field PTP, the physical base survey, motion accuracy and later camera coverage remain unverified.

## 12. The articulation fixture is not a validated robot model

`phase14-arm.usda` is an articulation fixture. The candidate's own README requires that cooking, mass properties, contact, drive limits and unknown-space behaviour be checked in the target simulator before the file is treated as a validated robot model. Receipt `R-arm`. No claim in this monograph depends on it.

## 13. The Huber scale-lock's small error is a pinned-target property

The pinned target depth error is 1.0673 mm (0.0219%) under injected affine corruption and 10% outliers. The anchor population tells a different story: anchor MAE 477.752 m and RMSE 2,183.703 m over 16,150 anchors in disparity mode. Receipts `R-report`, `R-metric`; claims `M-20`, `M-21`.

**Why it is listed.** Quoting 1.067 mm alone would misrepresent the fit. Both figures are published together.

## 14. Seeded-surfel hole reduction carries a 60.84 mm temporal error

Holes fall from a paired baseline of 215,659 to 10,544 (95.11% reduction) with 0 newly unfilled and 16/16 checks true, but the temporal absolute error is 60.84 mm. Receipt `R-seed`; claim `M-26`. The reduction figure is not a temporal-accuracy claim.

## 15. The metric gate is 192x128, not 4K

The metric dimension verification ran at 192x128 pixels, 16 frames, a 24 mm lens on a 36x24 mm sensor, with a dolly range of 7.0 m to 3.0 m. Receipts `R-metric`, `R-report`; claim `M-18`.

**Non-claim `N-10`.** No 4K result is claimed (`U-11`). A 1280x720, 81-frame corridor render exists in the private scripts but is not a metric receipt and is not cited as evidence.

## 16. Suite receipts are historical, and one authoring claim was wrong

Suite receipts from the same root directory collected different counts:

| Receipt | Collected | Result | Plugins |
| :-- | --: | :-- | :-- |
| `R-recheck` | 290 | 290 passed in 121.58 s | anyio |
| `R-suite348` | 348 | 348 passed in 119.61 s | anyio + asyncio, Thor site-packages appended |
| `R-suite543` | 543 | 543 passed in 154.44 s | anyio + asyncio, Thor site-packages appended |
| `R-recheck-20261224` | 563 | 563 passed in 177.37 s | anyio |

The candidate tree grew and the plugin configuration changed. **The counts are not comparable and must never be summed or quoted as "the" test count** (`T-05`).

**A claim made during authoring was wrong, and it is withdrawn.** An earlier version of this file stated that the current candidate could no longer import modules exercised by `R-recheck` — the AlphaEarth fetcher, the Draco/B3DM decoder and the live-BVH traversal — because no file named `alpha_earth*.py` exists in the tree. A fresh run on 2026-12-24 disproved it: all three tests **pass**, and the whole suite collects **563 items and passes in 177.37 s** with zero collection errors (`T-07`, `R-recheck-20261224`). That functionality is implemented inside existing modules; the earlier inference assumed a file-naming convention that does not hold.

**What remains true.** The 290-test receipt is historical and must not be quoted as the current suite size (`N-09`). `PRIVATE-CORE` is now at a clean commit `dcd9755` with no uncommitted modifications (`P-01` closed), and `PRIVATE-PHASES13-15` is still not a git checkout at all but a patch-based candidate (`P-02`).

**One environment caveat.** The candidate's `.venv` is a symlink to the main repository's virtual environment, and a `riemann_world.pth` file in that environment puts the main repository on `sys.path`, so the suite runs in a shared, non-hermetic environment. In the fresh run the `riemann_world` package resolved to the candidate's own files, but a reviewer should know that the environment permits resolution from the main tree.

**Requirement.** Re-run the suite if the candidate changes, and hash the new log into `SHA256SUMS`.

## 17. Modules named in the architecture description do not exist

| Named module or package | Status at authoring time |
| :-- | :-- |
| `physics/catwalk_physics_engine.py`, `physics_audit_gate.py`, `gaze_solver.py` | No `physics/` package exists in either private tree (`U-16`). |
| `relight_sh3_palette.py` | Not present in either tree (`U-15`). The frozen-geometry SH3 relighting palette is therefore `candidate`. |
| `hk_*` territory compilers inside the candidate | Present only in `PRIVATE-CORE` (13 `hk_*` modules plus `hong_kong_ingestor.py`, `helicopter_comfy_projector.py`, `ktx2_decoder.py`), not in the phases 13–15 candidate (`U-17`). |

## 18. Pillar-5 receipts were not located

The following are asserted by the architecture description but have **no receipt in either private tree**: the `INV-1..6` validator and its sub-4 ms timing (`U-01`); 0.395/255 clean-plate parity (`U-02`); measured off-axis frustum equivalence (`U-03`); 0.80 mm stance slip (`U-04`); 96 Hz social-force plus control-barrier-function avoidance (`U-05`); G2 clothoids and C3 quintic minimum-jerk kinematics (`U-06`); the 1,224.6 mm unpinned monocular comparator (`U-07`); the 2D-to-3DGS colonnade collapse (`U-08`); EXP-02 and EXP-03 reports (`U-09`); the Sim(3) A/B (`U-10`); the under-128-statement Sculta sharding rule (`U-13`); UsdPhysics export (`U-14`).

**Consequence.** The monograph carries these as `candidate`; no unrun performance claim appears in Chapters 1–7, and the twelve pre-registered protocols (`U-01`..`U-12`, the rows above that have a manifest) are collected in Appendix D. None of them may be used as a claim limitation in any patent drafting (held outside the academic package and not part of it). Supplying a receipt path raises the tier; nothing else does.

## 19. What the system does not do

`N-01` no newly pretrained base text-to-video foundation model · `N-02` no production factor-graph LiDAR-inertial SLAM replacement · `N-03` no trimmed parametric or NURBS CAD kernel · `N-04` no native MLX diffusion inference · `N-05` no deployed Isaac Sim integration · `N-06` no device driver · `N-07` open-loop navigation is not safe · `N-08` field registration is unverified · `N-09` the 290-test receipt is historical and must not be quoted as the current suite size · `N-10` no 4K evidence · `N-11` no real-disocclusion portal performance · `N-12` the bridge test establishes neither sensor precision nor motion performance.

## 20. Falsification gates

Each pillar carries a pre-registered observation that would falsify its central claim. These are stated so a reviewer can attempt to break the work.

| Pillar | Central claim | Observation that would falsify it |
| :-- | :-- | :-- |
| 1 | Sub-2 mm FP16 multi-chart fidelity inside $r_0$ | A fresh run reporting multi-chart RMS above 2.0 mm at 10 m, or a handoff that loses coverage. |
| 2 | Covariances stay positive-definite through chart pushforward | A receipted case where $J\Sigma J^\top$ fails a Cholesky test for full-rank $J$. |
| 3 | Cayley drift conserves the norm; encoding suppresses diagonal aliasing | A step with $\lVert U\mathbf{z}\rVert \neq \lVert\mathbf{z}\rVert$ beyond float64 rounding, or axial sidelobes rising above the diagonal peak. |
| 4 | Scans compile to watertight B-Rep solids | A stage receipt with non-manifold edges above 0 or z error above the 1 mm gate. |
| 5 | Scale-lock holds under injected corruption | A pinned target error above the 5 mm gate under the same injected affine plus 10% outliers. |
| all | Receipts certify the published tree | A fresh full-suite run that fails, or a receipt whose exercised modules are absent from the tree being published. |

---

## 21. An objection to the precision table that turned out to be wrong

An earlier version of this file claimed that Table 4.1 was internally inconsistent, because at 10 m it reports a `Multi-Chart Mean` of 1.9632 mm and a `Multi-Chart RMS` of 1.2158 mm, and RMS cannot be below the mean for one error sample.

**That objection was wrong and is withdrawn.** The benchmark source computes two different statistics, and its own gate comments name them:

- `Multi-Chart Mean` = mean of the **3-D Euclidean error norm**, `torch.linalg.norm(diff, dim=-1).mean()` = 1.9632 mm.
- `Multi-Chart RMS` = **per-axis RMS**, `torch.sqrt((diff * diff).mean())` over all components = 1.2158 mm.

The corresponding 3-D RMS is `√3 × 1.2158 = 2.1058 mm`, which restores `mean 1.9632 ≤ RMS 2.1058`. The independent verifier's 2.0733 mm at 10 m (`M-45`) is a **3-D RMS**, so it agrees with 2.1058 mm rather than with 1.2158 mm; integrating binary16 round-to-nearest variance over the binades of a 10 m shell gives an analytical 3-D RMS of 2.0794 mm, matching the verifier to 0.006 mm.

**What is still wrong.** The receipt's summary header drops the qualifiers the code carries, so the two columns read as the same statistic. Table 4.1 must print `mean 3-D error (mm)` and `per-axis RMS (mm)`, and should add the 3-D RMS column. See `EVIDENCE-TO-CLAIM-MATRIX.md` §4.1.

## 22. The contraction Jacobian was published with a wrong coefficient

The outer-branch Jacobian was published as

    J = (f(r)/r) I + (f'(r)/r - f(r)/r^2) x x^T

The correct expression is

    J = (f(r)/r) I + (f'(r)/r^2 - f(r)/r^3) x x^T = (f(r)/r)(I - xhat xhat^T) + f'(r) xhat xhat^T

The published form is wrong for every `‖x‖ > r0`: it is off by a factor of `1/r` in the rank-one term, and it is dimensionally inconsistent — the first term has units of inverse length, the second is dimensionless. The error is invisible at the seam `r = r0`, where both coefficients vanish, which is exactly why the seam-continuity check that validated the formula did not catch it. A central-difference Jacobian at four test points matches the corrected form to 1e-10 and disagrees with the published form by up to 5.35.

The corrected formula has been substituted in `paper/THESIS-OUTLINE.md` and `paper/main.tex`; the patent draft is held outside the academic package and is not part of it. The seam-continuity claim is unaffected: both coefficients vanish at `r = r0`, so `J = I/r0` there in either form. **This error was found by an adversarial review, not by the project's own checks** — which is the argument for keeping that review step. The corrected form is now machine-checked (`F-15`), so this class of error cannot recur silently in the manuscript.

---

## 23. The frequency table is not uniformly separated

The 32-band positional-encoding table — the first 16 zeta zero ordinates normalised by the first, concatenated with `ln p` for the first 16 primes — is entirely public mathematics, so its spacing can be checked by any reader. It does not pass a uniform-separation test:

| Quantity | Value |
| :-- | :-- |
| Minimum pairwise gap inside the 16 normalised ordinates | 0.105042 |
| Minimum pairwise gap in the combined 32-band table | 0.013669 (11th ordinate vs `ln 43`) |
| Second-smallest combined gap | 0.023153 (`ln 53` vs 12th ordinate) |
| Cross-bank gaps below 0.05 | 6 |
| Closest approach to an exact second harmonic | 0.0295% (14th ordinate vs twice the 4th) |

The combined minimum is 7.7 times narrower than the minimum inside the zeta half alone, because the two halves overlap in range and nothing separates them.

**Consequence.** Any sentence claiming that level repulsion prevents clustering in this table is refuted by direct inspection. The monograph therefore makes no GUE or random-matrix claim; the anti-aliasing argument rests only on the unconditional statements in `F-14`, and this defect is recorded here rather than left for a referee to find.

---

## 24. The planetary baseline was the wrong comparison

The headline contrast in Pillar 1 — contracted FP16 at 1.2158 mm per-axis RMS at 10 m against raw Earth-centred bfloat16 at about 4.11 km — conflates two independent stages. An independent four-way ablation (`M-46`, `verifier/geodetic_ablation.py`) separates them:

| Distance | raw ECEF BF16 | plain ENU FP16 | plain ENU FP32 | contracted FP16 |
| :-- | --: | --: | --: | --: |
| 0.5 m | 1.176e7 mm | 0.0917 mm | 0.000011 mm | 0.1089 mm |
| 10 m | 1.176e7 mm | 2.1780 mm | 0.000267 mm | 2.0825 mm |
| 26 m | 1.176e7 mm | 5.3645 mm | 0.000658 mm | 5.3733 mm |
| 100 m | 1.176e7 mm | 21.0287 mm | 0.002557 mm | 105.1076 mm |
| 1 km | 1.177e7 mm | 231.6726 mm | 0.018849 mm | 10705.6730 mm |

**FP64 origin subtraction alone removes the planetary-scale error.** At 10 m the contracted chart is only 4.6% better than plain ENU in FP16; at 26 m they are equal; beyond that plain ENU is far better in a single chart. A geospatial reviewer would recognise the original contrast as a strawman, because origin subtraction into a local frame is universal practice.

**What the contraction actually buys.** Bounded tensor magnitude inside `‖u‖ < 2`; overflow immunity for low-precision neural blocks; the fixed-anchor depth encoding that eliminates horizon scale-breathing; and mantissa allocation matched to optical disparity. Those are the claims Pillar 1 should make, and they are not the same claim as raw positional precision at 10 m.

**Correction applied.** The package now carries the four-way ablation as `M-46`, and the scope notes on `M-01` and `M-03` state that the planetary baseline is eliminated by origin subtraction alone.

---

*Nothing in this file is legal advice; patent, trademark and licensing questions are for review by qualified counsel.*
