# Evidence-to-Claim Matrix — Riemann-World™

**Author of record:** Kin Cheong Yim (嚴健鏘) · ORCID `0009-0005-9520-0033` · Independent Researcher, Hong Kong
**Repository:** `tomyimkc/riemann-world-thesis` · **Release:** `v1.0.0` · **Authoring date:** 2026-12-24
**DOI:** `10.5281/zenodo.25604108` *(version DOI; concept DOI `10.5281/zenodo.25603599`)*

> This file is the credibility spine of the monograph. Every number, theorem, table row and figure in the public text points at a row here, and every row points at a receipt with a SHA-256. A claim with no row here is not made. A row whose tier is `candidate` is a claim we decline to assert as measured.

---

## 1. How to read this file

### 1.1 Evidence tiers

| Tier | Meaning | What it requires |
| :-- | :-- | :-- |
| `formally-proved` | Machine-checked in Lean 4 with zero `sorry`, zero `axiom`, zero `native_decide`. | A passing `sh sample/check.sh` run, and the theorem statement recorded in `sample/RiemannWorldProofs.lean`. |
| `hardware-benchmarked` | Measured, with a receipt file whose SHA-256 is listed in §2.4. | The receipt exists, is hashed, and the scope note in the row is carried into the text. |
| `visually-verified` | Confirmed by inspecting a rendered artifact. | The artifact is named and its limitation is stated. |
| `candidate` | Asserted by design or by an unlocated receipt. **Not** a measured result. | It must be labelled `candidate` wherever it appears, and must not be used as a claim limitation. |

### 1.2 Path conventions

Private artifacts are referred to by logical root, never by filesystem path:

- `PRIVATE-CORE/…` — the Phases 1–12 production tree.
- `PRIVATE-PHASES13-15/…` — the Phases 13–15 candidate tree.

Receipts in §2.4 are all under `PRIVATE-PHASES13-15/outputs/validation/`. The mapping from logical root to a real location is deliberately withheld; it is available to a reviewer under NDA.

### 1.3 What a row may not do

A row may not upgrade a tier, average two runs into a single figure, drop a scope note, or cite a number that appears nowhere in its receipt.

---

## 2. Provenance and integrity

### 2.1 Private-core state at authoring time

| Item | Value |
| :-- | :-- |
| `PRIVATE-CORE` git commit | `dcd97554b1beb203d523dd84889b602396abaaa3` |
| Commit timestamp | 2026-12-25 00:07:33 +0800 |
| Uncommitted modifications | **none — clean working tree** (the previously uncommitted work is committed as `dcd9755`) |
| `PRIVATE-PHASES13-15` git commit | `d7baa07b7d747f74de68177da178ab9afc0bcf0c` (2026-12-25 06:44:22 +0800); the patch set was checked against a clean archive of `ee9b7b9` |

**Consequence.** The receipts in §2.4 were recorded on 2026-12-15, 2026-12-16 and 2026-12-24. Only `R-recheck-20261224` describes the candidate tree as it is now; the earlier receipts are historical. See `T-05`, `T-06`, `T-07` and `FAILURE-SHOWCASE.md` §16.

### 2.2 Source-tree digests

Aggregate SHA-256 over the sorted `<sha256>  <relative path>` lines of every `.py` file under `riemann_world/` and `tests/`, excluding `__pycache__`:

| Logical root | Files | Bytes | Aggregate SHA-256 |
| :-- | --: | --: | :-- |
| `PRIVATE-CORE` | 88 | 4,483,886 | `73d0e028107ca377427d567336607c1278af7a9c6e0f3e53444643fa3c82fc5a` |
| `PRIVATE-PHASES13-15` | 116 | 3,536,600 | `5ea8fcbaef77b0df6cd5b7972167a64238589dcbef34425eb12dd5f33e221c56` |

Recompute (from the private root, no network):

```sh
python3 - <<'PY'
import hashlib, os
root = "."                      # the private root
subs = ["riemann_world", "tests"]
lines = []
for sd in subs:
    for dp, dn, fn in os.walk(os.path.join(root, sd)):
        dn[:] = [d for d in dn if d != "__pycache__"]
        for f in sorted(fn):
            if not f.endswith(".py"):
                continue
            p = os.path.join(dp, f)
            h = hashlib.sha256(open(p, "rb").read()).hexdigest()
            lines.append(h + "  " + os.path.relpath(p, root))
lines.sort()
print(hashlib.sha256(("
".join(lines) + "
").encode()).hexdigest())
PY
```

### 2.3 Per-file receipts

`SHA256SUMS` in the repository root contains the same 29 entries in strict `sha256sum -c` format. `scripts/verify_artifacts.py` reports absent files as `PRIVATE (not present in the public repo)` rather than failing, because the receipts are intentionally not published — only their hashes are.

### 2.4 Receipt inventory

| Key | Receipt (logical path) | Bytes | Recorded (local) | SHA-256 |
| :-- | :-- | --: | :-- | :-- |
| `R-arm` | `PRIVATE-PHASES13-15/outputs/validation/phase14-arm.usda` | 4,965 | 2026-12-15 20:14 | `8e6e4cca13f7cf8b11de1ac66937706891383b1d87a0f5623458e053ef81e229` |
| `R-bench` | `PRIVATE-PHASES13-15/outputs/validation/benchmarks.log` | 3,470 | 2026-12-15 20:17 | `d6b48d4dd2f1eca959b576e1f9aeb8655b728e8830baacff5ee228d330c3446b` |
| `R-bench2` | `PRIVATE-PHASES13-15/outputs/validation/next-bench2.log` | 3,454 | 2026-12-15 20:14 | `465f60c930020a6a5dfc24fae58a034be1961d38dc743f896bffea53a412c262` |
| `R-bridge` | `PRIVATE-PHASES13-15/outputs/validation/thor-bringup/bridge/README.md` | 4,184 | 2026-12-15 23:00 | `baa2843b04dbbf94787baae81b491ea3498c219ada34be6dfab5ed5f97ad6923` |
| `R-bringup` | `PRIVATE-PHASES13-15/outputs/validation/thor-bringup/REPORT.md` | 11,056 | 2026-12-15 23:11 | `89643324c9be296f26fd490663d82ed56e9bbe4429ff5a193623243dee7d6100` |
| `R-combined` | `PRIVATE-PHASES13-15/outputs/validation/combined1.log` | 580 | 2026-12-15 20:14 | `76a1b2cf5fc28cdc437543123f71512fad6bd74ac8cf5fc2e3cbb85b2f4549b7` |
| `R-corridor` | `PRIVATE-PHASES13-15/outputs/validation/corridor.log` | 570 | 2026-12-15 20:14 | `21fc0f3615ed8b0439ab9e3f2f34318751742872b4523f6a8ce53034615adb4c` |
| `R-fullsuite` | `PRIVATE-PHASES13-15/outputs/validation/full-suite.log` | 31,751 | 2026-12-15 20:16 | `ea54d4e8ec81b35d8c2e66d26c102764b1abb195ce3304712ee391c09d97f54a` |
| `R-latency` | `PRIVATE-PHASES13-15/outputs/validation/latency-retest.log` | 696 | 2026-12-15 20:16 | `d7dd78e5b4bd5edbfc53337f462adfe172c69d32640d7aa54e772a7aaf97a035` |
| `R-metal` | `PRIVATE-PHASES13-15/outputs/validation/metal.log` | 98 | 2026-12-15 20:14 | `be9717131edf3ed2d7115da18dc32c4855b3d5aa6a9945f91d65c1139a4c49b0` |
| `R-metalbench` | `PRIVATE-PHASES13-15/outputs/validation/benchmark-metal.log` | 235 | 2026-12-15 20:14 | `38a2322592b40f52bbf6d33de0e41550e7916a7b0a2694849d1fac2d5c980cd9` |
| `R-metric` | `PRIVATE-PHASES13-15/outputs/validation/metric-check.log` | 3,397 | 2026-12-15 20:17 | `a832b19c1a18b775664db3d93f83d0449c833fbc4be0036fd3ac274bd7bf1c2b` |
| `R-portal` | `PRIVATE-PHASES13-15/outputs/validation/portal.log` | 983 | 2026-12-15 20:17 | `96680e670e44c7c0e9b67b200c2d4e8ecb07965ce67266dea3fdc3bc286a999b` |
| `R-recheck` | `PRIVATE-PHASES13-15/outputs/validation/recheck.log` | 30,721 | 2026-12-15 20:18 | `7e1d1834e925c123647af9a1fc9ef3b0e46433f29bc0591625ceec33678df9dc` |
| `R-recheck-20261224` | `PRIVATE-PHASES13-15/outputs/validation/recheck-20261224.log` | 58,242 | 2026-12-24 13:55 | `546e4e95f306f3c34621f106e6b82e393be82973fa7e924eb5b6582d04a484b4` |
| `R-replay` | `PRIVATE-PHASES13-15/outputs/validation/render-replay.log` | 270 | 2026-12-15 20:17 | `70d2ddf6caa7078382ce8671f5914e2cf1394b140035432487697fd21c198839` |
| `R-replay2` | `PRIVATE-PHASES13-15/outputs/validation/replay.log` | 271 | 2026-12-15 20:14 | `618f53d504f5218605afa375b9b3bb1abc73a6980a0efdf32dc6f9c5f8607341` |
| `R-report` | `PRIVATE-PHASES13-15/outputs/validation/metrics/metric_verification_report.json` | 15,809 | 2026-12-15 20:17 | `65d477b7da1e4ea58a5b053d768a618e9bf10bf00f5fae28b4b0b3d149eb6491` |
| `R-seed` | `PRIVATE-PHASES13-15/outputs/validation/seed-check.json` | 871 | 2026-12-15 20:17 | `6a9f452406d8cd6c158a28103a7ef6e9271b1874c7b6555f71151cfcede7abcb` |
| `R-sensor` | `PRIVATE-PHASES13-15/outputs/validation/sensor-replay.log` | 415 | 2026-12-15 20:16 | `791bc4bd63872bf73c40e4c8799d439b1107ff6566554a68ffd787ab0f4f3d44` |
| `R-suite348` | `PRIVATE-PHASES13-15/outputs/validation/thor-bringup/suite-final.log` | 37,314 | 2026-12-15 23:08 | `9ac41868802d20c99b2d29e43784d245bc722dfa0433680504611e314203836a` |
| `R-suite543` | `PRIVATE-PHASES13-15/outputs/validation/wheel-world/suite.log` | 57,346 | 2026-12-16 01:22 | `272b678498fab8eb5ad3970dcfdf9bd5f599e97a1d90df2a89465459b4d3d544` |
| `R-thorcli` | `PRIVATE-PHASES13-15/outputs/validation/thor-cli-tests.log` | 99 | 2026-12-15 20:43 | `2231e896121ba3825bd447ba1754bbbb25fe866958c80dceea528d170d3a8baa` |
| `R-thorfixes` | `PRIVATE-PHASES13-15/outputs/validation/thor-fixes/REPORT.md` | 8,016 | 2026-12-15 23:39 | `c356da2bd9d906ca11f4d77a60d110e79095a97f936c604a31fa63993db7d070` |
| `R-thorlio` | `PRIVATE-PHASES13-15/outputs/validation/thor-validation/lio/README.md` | 6,667 | 2026-12-15 23:49 | `44a74853c9e25d804c5785ff0b8001d3fa7c982ab3d1ff61ec18a452167ab33d` |
| `R-thorregr` | `PRIVATE-PHASES13-15/outputs/validation/thor-regression.log` | 818 | 2026-12-15 22:36 | `a4251ffce83f75dfe880cec54e8d3d489cfb7eef445015d1357ac4867cb00bab` |
| `R-thortests` | `PRIVATE-PHASES13-15/outputs/validation/thor-tests.log` | 100 | 2026-12-15 20:46 | `94f665816a92c168852d74c476d1dbc8a22143f4aee653f04b97092afca6f611` |
| `R-thorval` | `PRIVATE-PHASES13-15/outputs/validation/thor-validation/README.md` | 6,272 | 2026-12-15 23:51 | `de90c91df22592334215811998cbb8c3a73812bf7ad71102068838670fc1d1fc` |
| `R-wheel` | `PRIVATE-PHASES13-15/outputs/validation/wheel-world/README.md` | 4,785 | 2026-12-16 01:24 | `d74f72a392080b2dc0124be5bdeb4611d1bde8407f595f8a9d231a1bd1878264` |

---

## 3. Formal claims (Lean 4)

**Tier status: `formally-proved` for the statements listed below.** Two independent layers are verified, both on Lean `4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), both with zero `sorry`, and both audited to depend only on `propext`, `Classical.choice` and `Quot.sound`:

- `sample/` — **core only, no Mathlib**. `sh sample/check.sh` prints `OK: 0 sorry` and exits 0. Rows `F-01`..`F-08`.
- `sample-mathlib/` — **Mathlib `v4.36.0`** (commit `fc4f59e5`), nine modules, 207 theorems and 88 lemmas. `sh sample-mathlib/check.sh` prints `OK: 0 sorry` and exits 0 with all nine wired in, and all 295 declarations were audited with `#print axioms` to depend only on `propext`, `Classical.choice` and `Quot.sound`. Rows `F-09`..`F-21`.

Neither file contains `sorry`, `axiom`, `native_decide`, `partial` or `unsafe`.

**What neither layer proves.** The three-dimensional contraction is now proved to be a C¹ diffeomorphism onto `B_2(0)`, with an explicit Fréchet derivative at every point and `¬C²` at a seam point (`F-15`); `¬C²` at *every* seam point, and `C^{1,1}` regularity, are not proved. The log-Cholesky parameterisation **is** formalised as a bijection onto the positive-definite cone (`F-18`), and the Jacobian pushforward is proved functorial and positivity-preserving; the affine-invariant curve is proved to start at `S0`, have derivative `V` at `0`, stay positive-definite and be congruence-equivariant (`F-19`); the affine-invariant **metric**, geodesic distance and length minimisation are not formalised. The componentwise trajectory identity on the sphere, hyperboloid and SO(3) factors **is** proved (`F-21`); the 32-dimensional product manifold as a manifold, the port-Hamiltonian term, general multi-axis rotation composition, SE(3) screw curves and the measure-theoretic CFM equivalence are not formalised. Multi-step Cayley closure in SO(n) **is** proved (`F-17`); the semigroup law is false and is not claimed, and IEEE-754 behaviour is not modelled, though a real-arithmetic backward-error bound is proved. The hyperboloid **is** now a metric space with the `arcosh` distance, and the entailment cones form a preorder on the restricted domain `κ ≤ ‖x_s‖` (`F-20`); the arcsin angular interpretation, cone anti-symmetry, manifold or path-length structure and the scene-graph hierarchy are not formalised. No ray-cone or visibility equivalence, occlusion ordering, lens distortion, nonlinear warp or discretisation is proved; the vanishing-point and shift-lens statements that *are* proved are listed in `F-16`. `TOOLCHAIN.md` and `sample-mathlib/README.md` record both scopes.

| ID | Claim (proved) | Pillar | Tier | Notes |
| :-- | :-- | :-- | :-- | :-- |
| `F-01` | `phi_seam_value : phi r0 r0 = 1` (r0 ≠ 0); `phiInv_phi : phiInv r0 (phi r0 r) = r` (0 < r0); `phi_phiInv : phi r0 (phiInv r0 u) = u` (0 < r0, u < 2) — an explicit two-sided inverse, hence a bijection between the radial profile and `[0,2)` | 1 | formally-proved | Scalar radial profile over `Rat`. The three-dimensional map is **not** formalised. |
| `F-02` | `phi_mono : r1 ≤ r2 → phi r0 r1 ≤ phi r0 r2` (0 < r0), with `phi_nonneg`, `phi_lt_two`, `phiInv_nonneg` | 1 | formally-proved | Proved on all of `Rat`, hence on `[0,∞)`. |
| `F-03` | `phi_seam_branches_agree : r0 / r0 = 2 - r0 / r0` and `phi_seam_deriv_agree : 1 / r0 = r0 / (r0 * r0)` (r0 ≠ 0) | 1 | formally-proved | Algebraic seam agreement only. **Not** a continuity or differentiability theorem over the reals. |
| `F-04` | `gram_transpose_eq : transpose (mul L (transpose L)) = mul L (transpose L)` and `congruence_gram : mul J (mul (mul L (transpose L)) (transpose J)) = mul (mul J L) (transpose (mul J L))`, with `transpose_mul` and `mul_assoc` | 2 | formally-proved | **2×2 only** in this layer. Gram-form symmetry and congruence closure. Positive-definiteness is proved in the Mathlib layer at arbitrary finite `n` (`F-10`). |
| `F-05` | `cayley_core_norm_conservation : sub y z = smul h (mulVec A (add y z)) → dot y y = dot z z` for a skew generator `A : Skew3`; `cayley_step_norm_conservation` with an explicit right inverse `G` of `I - (dt/2)A`; supporting `dot_mulVec_self_eq_zero : dot w (mulVec A w) = 0` | 3 | formally-proved | `Vec3` over `Rat` with a 3-parameter skew generator. Invertibility of `I - ½ΔtA` is a **hypothesis**; no matrix `U(Δt)` is defined. |
| `F-06` | `minkowski_hyperboloid_invariant : x0 * x0 = dot xs xs + K → -(x0 * x0) + dot xs xs = -K` | 3, 4 | formally-proved | Scalar identity with a 3-component `xs`. The Mathlib layer proves the same identity at arbitrary finite dimension (`F-12`); the hyperboloid manifold and its geometry are not formalised in either layer. |
| `F-07` | `horizon_ratio_depth : Z1 / Z2 = (projectV f cy Y Z2 - cy) / (projectV f cy Y Z1 - cy)`; `horizon_offset_ratio`; `horizon_ratio_crop_shift_invariant` under `v ↦ a·v + s` | 5 | formally-proved | Level pinhole camera, two points at the same non-zero height `Y`, with `f, Y, Z1, Z2 ≠ 0` and `a ≠ 0`. |
| `F-08` | `kRoi_eq_sCrop_mul_kMaster : kRoi f cx cy s ox oy = mul (sCrop s ox oy) (kMaster f cx cy)` and `frustum_crop_equivalence : mul (kRoi f cx cy s ox oy) R = mul (sCrop s ox oy) (mul (kMaster f cx cy) R)` for arbitrary `R : Mat3` | 5 | formally-proved | **Full 3×3 matrix form** for the shifted-crop case with sparse `K_master`, `S_crop` and `K_roi`. Not proved for independent ROI intrinsics, skew or anisotropic scaling, arbitrary resampling or a changed optical axis. |
| `F-09` | Radial profile over ℝ: `contDiff_phi : ContDiff ℝ 1 (phi r0)`, `continuous_phi`, `hasDerivAt_phi_seam : HasDerivAt (phi r0) (1 / r0) r0`, `continuous_deriv_phi`, `differentiable_phi`, `strictMonoOn_phi`, `phiInv_phi`, `phi_phiInv`, plus `continuous_radial` and `norm_radial_lt_two` for the three-dimensional map | 1 | formally-proved | Mathlib layer. C¹ holds for the **scalar** profile on ℝ; the 3-D map is proved continuous with `‖radial r0 x‖ < 2`, but 3-D surjectivity, the 3-D derivative at the seam and a 3-D diffeomorphism are **not** proved. |
| `F-10` | Positive-definiteness: `gram_posDef : (L * Lᵀ).PosDef` for `L.det ≠ 0`; `congruence_posDef`; `congruence_gram_posDef`; `gram_isHermitian` | 2 | formally-proved | Mathlib layer, arbitrary finite `n`. Requires the nonzero-determinant (full-rank) hypotheses; no Log-Cholesky parameterisation or covariance field is formalised. |
| `F-11` | Cayley unitarity: `cayley_transpose_mul_self : (cayleyU n dt A)ᵀ * cayleyU n dt A = 1`, `cayley_mul_transpose_self`, `cayley_inv_eq_transpose`, `cayley_dotProduct_preserved`, with invertibility discharged by `one_sub_smul_skew_det_ne_zero` | 3 | formally-proved | Mathlib layer, real skew `Aᵀ = -A` at arbitrary finite `n`. This closes the hypothesis the core-only layer had to assume. Not proved: multi-step composition, complex or unitary extension, finite-precision behaviour. |
| `F-12` | Hyperboloid identity at arbitrary dimension: `hyperboloid_invariant_fin`, `hyperboloid_level_iff_fin`, and `lorentz_boost_invariant` for a single-axis boost | 3, 4 | formally-proved | Mathlib layer. Algebraic level-set identity only; the manifold `L_K`, hyperbolic distance, entailment cones, general multi-axis boosts, the group law and the 32-dimensional product structure are **not** formalised. |
| `F-14` | Encoding: `linearIndependent_rat_log_primes : LinearIndependent ℚ (fun p : Nat.Primes => Real.log p.1)`; `injective_rot_two_primes`, `logPrimeRot_injective`, `logPrimePE3_injective` against `pow2FourierFE_periodic` and `pow2FourierFE_not_injective`; and the separable axial-floor identities `normAutocorr3D_axial`, `normAutocorr3D_diagonal`, `axial_ge_two_thirds`, with `axial_prediction_from_diagonal_rational : 2/3 + (1/3)·0.2003 = 22003/30000` | 3 | formally-proved | Mathlib layer, module `RiemannWorldEncoding`. The axial identity is proved pointwise, since the per-axis correlation depends on the base coordinate; the origin corollary recovers the form quoted in the text. Not proved: minimality of the 2π period, finite-precision behaviour, or that non-separable wavevectors are *required* to fall below 2/3. |
| `F-13` | Projective identities over ℝ: `horizon_ratio_depth_real`, `horizon_offset_ratio_real`, `horizon_ratio_crop_shift_invariant_real`, `kRoi_eq_sCrop_mul_kMaster`, `frustum_crop_equivalence_real`, plus the general affine crop `kRoiAffine_eq_affineCrop_mul_kMaster`, `frustum_affine_equivalence` and `det_affineCrop` | 5 | formally-proved | Mathlib layer. The affine crop covers anisotropic scaling, skew and translation. Not proved: ray-cone or visibility equivalence, any physical constraint on `R`, lens distortion, nonlinear warps, resampling. |
| `F-15` | Three-dimensional contraction: `contDiff_radial : ContDiff ℝ 1 (radial r0)`; `contDiffOn_radialInv : ContDiffOn ℝ 1 (radialInv r0) (Metric.ball 0 2)`; `hasFDerivAt_radial : HasFDerivAt (radial r0) (jacobian r0 x) x` for **every** `x`, with the corrected closed form (`jacobian_of_ge` gives `(f r0 ‖x‖/‖x‖)·id + (fDeriv r0 ‖x‖/‖x‖² − f r0 ‖x‖/‖x‖³)·(innerSL ℝ x).smulRight x`); `radialHomeomorph : OpenPartialHomeomorph R3 R3` with source `Set.univ` and target `Metric.ball 0 2`; and `not_contDiffAt_two_radial : ¬ ContDiffAt ℝ 2 (radial r0) (r0 • e0)` | 1 | formally-proved | Mathlib layer, module `RiemannWorldRadial3D`. **This machine-checks the Jacobian coefficient that was previously published wrongly.** Not proved: `¬C²` at every seam point (only at `r0 • e0`), and `C^{1,1}` regularity. |
| `F-16` | Frustum geometry: `depth_invariant_under_roi` (camera-frame depth is identical through master and ROI intrinsics under a rotation); `pixelRay_roi_eq_master_subrect` and `roi_world_ray_eq_master_subrect_world_ray` (an ROI pixel ray is the matching master sub-rectangle ray); `level_sensor_vertical_vanishing_at_infinity`; `shift_lens_elevation_shift` and `central_ray_elevation_shift_lens`; the negative result `pitch_vertical_vanishing_depth`, `pitched_vertical_vanishing_depth_cy_independent` and `pitched_vertical_vanishing_not_at_infinity`; and `rectification_sends_vertical_vanishing_to_infinity` | 5 | formally-proved | Mathlib layer, module `RiemannWorldFrustum`. **This proves the level-sensor fact and the negative result that narrowed one condition in the author's separate patent drafting** (that drafting is held outside this academic package and is not part of it). Ideal continuous pinhole only: no ray-cone or visibility equivalence, no occlusion ordering, no lens distortion, no resampling or discretisation. |
| `F-17` | Cayley iteration: `cayley_isSpecialOrthogonal`, `cayley_pow_isSpecialOrthogonal` (k-step closure in SO(n)), `cayleyU_neg_eq_transpose` (time symmetry), `cayley_denominator_nonexpansive`, and the backward-error bounds `cayley_backward_error_step : \|‖z̃_{j+1}‖ − ‖z̃_j‖\| ≤ ‖r_j‖` and `cayley_backward_error_kstep : \|‖z_k‖ − ‖z_0‖\| ≤ Σ_j ‖r_j‖` | 3 | formally-proved | Mathlib layer, module `RiemannWorldCayleyIter`. The norm used is the Euclidean ℓ² norm on `EuclideanSpace ℝ (Fin n)`, not the ambient sup norm on `Fin n → ℝ`; `euclidNorm_sq` proves `euclidNorm v ^ 2 = v ⬝ᵥ v`. This bounds how solver residuals accumulate — additively, with no exponential amplification — but does **not** model IEEE-754 arithmetic. The semigroup law `U(t₁)U(t₂) = U(t₁+t₂)` is false for the Cayley transform and is neither claimed nor proved. |
| `F-18` | Log-Cholesky parameterisation: `logCholeskyL_gram_posDef` (arbitrary `n`), `exists_unique_chol3`, and the equivalence `choleskyEquiv3 : (Fin 6 → ℝ) ≃ {S : Matrix (Fin 3) (Fin 3) ℝ // S.PosDef}`; covariance pushforward `pushCov_comp`, `jacobian_pushforward_comp_explicit`, `congruence_posDef`, `pushCov_posDef`, `jacobian_det_ne_zero`, `jacobian_pushforward_posDef` | 2 | formally-proved | Mathlib layer, module `RiemannWorldCholesky`. The bijection is proved for 3×3; the forward direction is proved at arbitrary `n`. Basis-independence of the Jacobian matrix is not separately proved. The SPD-manifold metric and the affine-invariant geodesic are **not** formalised here. |
| `F-19` | Affine-invariant curve: `spdCurve_posDef : (spdCurve S0 V t).PosDef`, `spdCurve_zero : spdCurve S0 V 0 = S0`, `hasDerivAt_spdCurve_zero : HasDerivAt (spdCurve S0 V) V 0`, `spdCurve_neg_time`, and `spdCurve_congruence : spdCurve (G S0 Gᵀ) (G V Gᵀ) t = G * spdCurve S0 V t * Gᵀ` | 2 | formally-proved | Mathlib layer, module `RiemannWorldSPDCurve`, using Mathlib's continuous-functional-calculus square root. The affine-invariant **metric**, the geodesic distance and length minimisation are deliberately **not** formalised; the congruence proof goes through a polar decomposition. |
| `F-20` | Hyperboloid geometry: `reversed_cauchy_schwarz : minkowskiInner x y ≤ -K` with `reversed_cauchy_schwarz_eq_iff`; tangent-space positive-definiteness `tangent_nonneg`, `tangent_eq_zero_iff`, `tangent_cauchy_schwarz`; the full `MetricSpace` instance `instMetricSpace` including `lorentzDist_triangle`; and the entailment-cone preorder `entailCone_refl`, `entailCone_trans`, `conePreorder` on `ConeDomain` | 3, 4 | formally-proved | Mathlib layer, module `RiemannWorldLorentz`. The cone relation is the cross-multiplied algebraic form, equivalent to the Klein-model quadratic form (`entailCone_iff_klein`); the domain restriction `κ ≤ ‖x_s‖` is mandatory because the half-aperture `arcsin(κ/‖x_s‖)` is undefined below it. Not proved: the arcsin angular interpretation, cone anti-symmetry, manifold or path-length structure, and any surrogate loss. |
| `F-21` | CFM trajectory kinematics: `sphereCurve_hasDerivAt` (antipodal cut locus excluded), `hyperCurve_hasDerivAt` (no cut-locus restriction), `so3Curve_velocity` and `so3Curve_velocity_inv` giving the left-trivialised body velocity `T_tᵀ·dT_t/dt = (1/(1−t))·so3Log(T_tᵀ·T₁)` for `0 ≤ θ < π`, and the componentwise product identity `cfmProduct_velocity` | 3 | formally-proved | Mathlib layer, module `RiemannWorldCFM`, ambient kinematics only. Only unit-axis single-angle Rodrigues curves are covered; `θ = π`, general SO(3) logarithms, multi-axis composition and SE(3) screw curves are not. No manifold or chart construction, no measure-theoretic CFM equivalence and no geodesic-minimality claim; the SE(3) bi-invariant-metric caveat is recorded in the doc comments. |

---

## 4. Measured claims

Two independent benchmark runs exist. Where they differ, both values are published and the row says so. **No confidence interval is claimed anywhere: the sample size is two runs.**

| ID | Claim | Value | Receipt | Tier | Scope and non-claim |
| :-- | :-- | :-- | :-- | :-- | :-- |
| `M-01` | FP16 multi-chart positional error at 10 m | mean 1.9632 mm, per-axis RMS 1.2158 mm | `R-bench`, `R-bench2` (identical) | hardware-benchmarked | Synthetic FP64 to ENU to contracted-FP16 benchmark. The two figures are **different statistics**: mean 3-D Euclidean error and per-axis RMS. The 3-D RMS is √3 × 1.2158 = 2.1058 mm. See §4.1. See also `M-46`: plain FP64-subtracted ENU in FP16 reaches 2.178 mm 3-D RMS at 10 m, so the contracted chart is only 4.6% better there. |
| `M-02` | FP16 multi-chart positional error at 0.5 m | mean 0.1016 mm, RMS 0.0645 mm | `R-bench`, `R-bench2` | hardware-benchmarked | Same benchmark. |
| `M-03` | Raw BF16 ECEF positional error at 0.5 m and 10 m | 4,111,645.19 mm and 4,111,652.78 mm (about 4.11 km) | `R-bench`, `R-bench2` | hardware-benchmarked | **Not** meter-scale. Any text saying "meter-scale BF16 jitter" is wrong and must be corrected. This column is a mean 3-D Euclidean error. It is removed by FP64 origin subtraction alone (`M-46`), so it is not the baseline against which the contraction should be measured. |
| `M-04` | Single-chart FP16 error at 1 km and 50 km | 11,894.9075 mm and 24,399,302.2017 mm | `R-bench`, `R-bench2` | hardware-benchmarked | This is the failure the multi-chart atlas exists to prevent. |
| `M-05` | Chart handoff representation error | max 2.734e-4 mm over 8,000 handoffs; coverage delta 0.0 | `R-sensor` | hardware-benchmarked | Representation precision only. The replay has **no packet timing** and records `trusted_metric_depth=false`. Not a sensor-accuracy claim. |
| `M-06` | Corridor roam | 60.0 m, 24 steps, 5 charts, 4 handoffs, 0 penetrations (SDF ≤ 0) | `R-bench`, `R-bench2` | hardware-benchmarked | |
| `M-07` | Corridor minimum SDF clearance | 1.6000 m (run A) / 1.4085 m (run B) | `R-bench` / `R-bench2` | hardware-benchmarked | Publish the range, never a single figure. |
| `M-08` | Corridor local FP16 coordinate RMS | 1.1556 mm (A) / 1.1575 mm (B), gate < 2.0 mm | `R-bench` / `R-bench2` | hardware-benchmarked | |
| `M-09` | Geodesic versus straight-line cost | 5,508.13 vs 715,145.19 (129.83x) / 4,928.67 vs 714,816.50 (145.03x) | `R-bench` / `R-bench2` | hardware-benchmarked | A cost ratio. It is **not** a navigation-quality or safety claim. |
| `M-10` | SE(3)² actor orthogonality | max abs(det R − 1) 2.38e-7 (A) / 3.58e-7 (B); max abs(RᵀR − I) 4.17e-7 / 4.77e-7 | `R-bench` / `R-bench2` | hardware-benchmarked | |
| `M-11` | Zeta + log-prime versus power-of-two Fourier positional encoding, diagonal far-field sidelobe | peak 0.2003 vs 1.0000 (4.99x suppression); mean 0.0464 vs 0.1551 | `R-bench`, `R-bench2` | hardware-benchmarked | **Diagonal only.** Must be quoted together with `M-12`. |
| `M-12` | Axial far-field sidelobes remain high | zeta 0.7587, log 0.7244, log-RMS 0.7289 (matched BF16 peaks) | `R-bench`, `R-bench2` | hardware-benchmarked | Scope boundary: the encoding does **not** eliminate aliasing along axes, and this is structural rather than a defect of the frequency set. For any axis-separable encoding with per-axis norm `M`, a shift along one axis leaves two thirds of the vector unchanged, giving the exact identity `C(Δ,0,0) = 2/3 + (1/3)·C₁D(Δ)`. With the measured diagonal peak `C₁D = 0.2003` this predicts 0.7334, inside the measured 0.72–0.76. Suppressing axial sidelobes below 2/3 requires non-separable 3-D wavevectors, not different 1-D frequencies. The identity is machine-checked in the Mathlib layer (`F-14`). |
| `M-13` | Cayley raw relative drift over 100 steps | 1.06096e-5 (A) / 1.62721e-5 (B) | `R-bench` / `R-bench2` | hardware-benchmarked | Finite-precision drift. Exact conservation is `F-05`, a theorem, not a measurement. `F-17` bounds how such residuals accumulate; it does not model IEEE arithmetic. |
| `M-14` | Renormalized visual energy over 100 steps | 4.00132 to 3.99993, max drift 0.007011 (A); 3.99962 to 4.00088, 0.004549 (B) | `R-bench` / `R-bench2` | hardware-benchmarked | A renormalization step exists and must be disclosed; this is not "zero drift". |
| `M-15` | Wall collision behaviour | 27 open-loop penetrations; 94 corrections totalling 13.951 m; after correction 0 penetrations and minimum SDF 0.1510 m | `R-bench`, `R-bench2` | hardware-benchmarked | **Open-loop navigation is not safe.** See `N-07`. |
| `M-16` | 360-degree pan permanence, 0-degree revisit | RGB PSNR 100.00 dB, depth RMSE 0.0000 m | `R-bench`, `R-bench2` | hardware-benchmarked | Cache-identity artifact, not an independent re-render. Must never be quoted as reconstruction quality. |
| `M-17` | 360-degree pan permanence, 180 degrees | cache opacity 0.000 to 0.875; consolidated PSNR 34.48 dB (A) / 34.49 dB (B); Gaussians 295 to 1,818 | `R-bench` / `R-bench2` | hardware-benchmarked | This is the meaningful permanence figure. |
| `M-18` | Pinhole pixel-to-metre back-projection | max dimension error 0.8333% (gate < 2.0%); max depth error 0.937 mm; Plücker unit error 5.96e-8, orthogonality 1.30e-8 | `R-metric`, `R-report` | hardware-benchmarked | **192x128 pixels, 16 frames, 24 mm lens on a 36x24 mm sensor.** Not a 4K result. See `U-11`. |
| `M-19` | Horizon scale-breathing | 0.000000 mm over a 15 m to 5,000 m jump with r0 = 25 m; naive min-max encoding shifts 0.3816 intensity | `R-report` | hardware-benchmarked | |
| `M-20` | Huber scale-lock under injected corruption | 1.0673 mm (0.0219%) with injected affine (scale 3.25, shift 0.14) plus 10% outliers; gate < 5 mm | `R-report`, `R-metric` | hardware-benchmarked | Must be quoted together with `M-21`. |
| `M-21` | Huber anchor statistics | anchor MAE 477.752 m, RMSE 2,183.703 m over 16,150 anchors, disparity mode; fitted scale 0.3077, shift −0.0431 | `R-report` | hardware-benchmarked | The target-depth error in `M-20` is small **because the target is pinned**; the anchor population is not. |
| `M-22` | Y-up 1:1 metre asset export | GLB 1.9997 x 1.9997 m (0.0163% error); USDA Y-up with metersPerUnit; 32-bit EXR AOV round-trip max absolute error 0.0 | `R-report` | hardware-benchmarked | |
| `M-23` | ComfyUI workflow validity | 6/6 workflows valid (UI v0.4 and API); 9 registered Riemann nodes | `R-report` | hardware-benchmarked | Structural validity, not render quality. |
| `M-24` | 360-degree blind-spot completion | +365 Gaussians (278 to 643); hole fraction 0.6725 to 0.2661; seam L1 0.0; Huber anchor MAE 0.2924 mm | `R-report` | hardware-benchmarked | One 96x48 equirect keyframe, offline SH360 mode, float16 means. Not a multi-panorama result. |
| `M-25` | Sculta director stage | z error 0.000191 mm (gate < 1 mm); horizon shift 0.0; watertight; 0 non-manifold edges; 9 canonical nodes; exports .glb, .step, .svg | `R-report` | hardware-benchmarked | Backend `sculta_server`. A stage-composition gate, not a general CAD-quality claim. |
| `M-26` | Seeded-surfel hole reduction | 10,544 holes versus paired baseline 215,659 (95.11%); historical baseline 222,998 (95.27%); newly unfilled 0; 16/16 checks true | `R-seed` | hardware-benchmarked | Temporal TAE is 60.84 mm and must be published alongside. |
| `M-27` | Deterministic replay | coverage XOR 0 pixels; opacity p99 absolute difference 4.768e-7; camera delta 0.0 | `R-replay`, `R-replay2` | hardware-benchmarked | Node timings differ between the two runs (0.037/1.462/3.217/2.254 s versus 0.028/1.329/2.254/3.280 s); only the outputs are stable. The replay covers geometry nodes 1-4 against a frozen job; the full diffusion run is out of scope. |
| `M-28` | Metal parity | depth 5.215e-8, rgb 5.364e-7, normals_enu 1.967e-6, opacity 2.384e-7, classification delta 0 | `R-metalbench` | hardware-benchmarked | |
| `M-29` | Dirichlet harmonic latency | 1024x1024 under 60 ms on CPU and MPS (asserted gate; 2 tests in 2.33 s) | `R-latency` | hardware-benchmarked | The gate is asserted by the test; the receipt records the pass, not a measured distribution. |
| `M-30` | Fixed-mask portal experiment | pair 1: MAE 678.464 to 15.908 mm, p99 1,033.385 to 733.951 mm; pair 2: MAE 273.498 to 104.747 mm, p99 2,226.875 unchanged | `R-portal` | hardware-benchmarked | Synthetic room with exact planes. **The p99 tail is unresolved**; mean improvement does not establish real-disocclusion performance. |
| `M-31` | 63 mm IPD stereo and MV-HEVC | exact 63 mm baseline, SBS/TB layouts, VTT tag `IPD 63.0 mm`, Apple MV-HEVC atom verification | `R-recheck` (tests `test_comfy_nodes`, `test_comfy_corridor_cli`, `test_end_to_end_twin`, `test_video_muxer`) | hardware-benchmarked | Test-verified geometry and container atoms. Not a rendered-quality or viewing-comfort claim. |
| `M-32` | Offline bridge depth guide | original integer-mm depth max 0.462 mm / RMS 0.06676; default rounded projection and blend max 20.484 / RMS 0.38221; optional pixel-centre fusion max 0.461 / RMS 0.06669; guide blended 1,171 of 608,000 pixels (0.193%); estimated pose contributes up to 1.963 mm displacement | `R-bridge` | hardware-benchmarked | Synthetic, noiseless, stationary fixture. The receipt states it establishes **neither physical sensor precision nor motion performance**. |
| `M-33` | Stationary rig residuals | Dec 14: yaw peak 88.6 deg, median recorded 530.83 mm, median with +90 deg 57.11 mm, p95 659.42 mm; Dec 16 first: 91.6 / 391.70 / 6.91 / 21.92; Dec 16 second: 90.2 / 433.52 / 21.47 / 116.18 | `R-wheel` | hardware-benchmarked | Residuals along the camera optical axis on changing visible subsets. |
| `M-34` | Two competing mounting estimates | recorded 91.67 mm forward, 23.69 mm right, 80.41 mm below; direct-plate 113.81 / 21.05 / 20.95 mm; alternate-subset medians 56.99 vs 46.30, 6.90 vs 27.17, 21.49 vs 20.63 mm | `R-wheel` | hardware-benchmarked | **The relative winner changes between subsets. Neither was promoted.** A shared rigid chassis offset is invisible to a two-sensor relative fit. |
| `M-35` | Cross-machine synthetic reproduction | Mac and Jetson CPU identical: 1,433,600 returns, 150 RGB-D pairs, 2,100 LiDAR poses, largest rotation 179.99943 deg, largest stationary-pivot displacement 0.667 mm, 86,395 voxels at 25 mm, 74,297 initially unknown, 45,151 behind camera, 16,268 coloured later (10,967 initially behind), 58,029 left uncoloured | `R-wheel` | hardware-benchmarked | Synthetic half-turn from a rest pose. The receipt states it cannot select the true physical mount or certify the field clock. |
| `M-36` | Offline LiDAR-inertial pose error | 10.63 mm / 0.517 deg over 41 poses (`R-bringup`); 10.63 mm / 0.733 deg and 12.84 mm / 0.733 deg (`R-thorlio`); 10.63 mm / 0.517 deg versus 13.38 mm / 0.818 deg (`R-thorfixes`) | `R-bringup`, `R-thorlio`, `R-thorfixes` | hardware-benchmarked | Offline, synthetic or fixture data. Field registration remains unverified (`N-08`). |
| `M-37` | Field telemetry snapshot | 11.246 V, LiDAR 9.98 Hz, RGB 14.96 Hz, 0 JT128 UDP drops, 6 pod services with retained process IDs and 0 automatic restarts | `R-thorval` | hardware-benchmarked | A single snapshot at 23:50:53 HKT. A separate pre-offline reading of 10.975 V with brakes and E-stop engaged is historical (`R-wheel`). |
| `M-44` | Independent verifier cross-check of the published equations | contraction round trip max error 2.710e-13 m; C¹ seam difference quotients converge to 1/r0 = 0.04 1/m; Cayley max per-step relative norm drift 3.671e-16 over 100 float64 steps with max abs(UᵀU − I) 8.882e-16; hyperboloid invariant residual 0.0; horizon-ratio relative error 3.851e-14; frustum identity residual 2.274e-13 | `verifier/riemann_world_verifier.py`, receipt hash `57df171f7e1f060f7316e8e99f78df7255741e18b5197ef6ea989adcb0b78244` | hardware-benchmarked | Independent stdlib re-implementation, **not** the production engine; its numbers need not match the private receipts. |
| `M-45` | Independent verifier FP16 fidelity | single-chart FP16 RMS 0.1099 mm at 0.5 m, 2.0733 mm at 10 m, 4.5856 mm at 25 m, 3.9425 mm over a uniform ball; BF16 truncation of ECEF-scale coordinates RMS 3.4106e7 mm | same | hardware-benchmarked | These are **3-D RMS** values, not per-axis RMS. At 10 m the private per-axis RMS is 1.2158 mm, whose 3-D RMS is 2.1058 mm; the analytical 3-D RMS for a 10 m shell is 2.0794 mm. See §4.1. |
| `M-46` | Four-way geodetic ablation, independent re-implementation | at 10 m: raw ECEF BF16 1.176e7 mm, plain ENU FP16 2.1780 mm, plain ENU FP32 0.000267 mm, contracted FP16 2.0825 mm; at 1 km: ENU FP16 231.67 mm against contracted 10705.67 mm; crossover at 26 m | `verifier/geodetic_ablation.py`, receipt hash `0b2702ab0d5e7b7239ac29fd2d318aae28464c6230dd8627ecfab73ead879149` | hardware-benchmarked | **FP64 origin subtraction alone removes the planetary-scale error.** The contraction changes 10 m precision by 4.6% and is worse than plain ENU FP16 beyond 26 m in a single chart. The contraction's value is bounded magnitude (`‖u‖ < 2`), overflow immunity, horizon scale-lock and optical-disparity matching — not raw positional precision at 10 m. The script's raw-ECEF figure differs from the private receipt's 4.1116e6 mm because the two use different rounding and sampling. |
| `M-38` | Auxiliary suite results | Metal 5 passed in 7.68 s (`R-metal`); corridor CLI 4 passed, 30 deselected, 31.67 s (`R-corridor`); physical-verification subset 36 passed in 3.84 s (`R-combined`); Thor 40 passed in 29.88 s (`R-thortests`); 10 passed in 8.62 s (`R-thorcli`); 62 passed in 30.23 s (`R-thorregr`) | as listed | hardware-benchmarked | Partial suites. Never aggregate these with `T-01` to `T-03` or `T-07`. |

---

### 4.1 The precision table's two statistics — resolved

An earlier version of this matrix flagged Table 4.1 as internally inconsistent, because at 10 m it reports a `Multi-Chart Mean` of 1.9632 mm and a `Multi-Chart RMS` of 1.2158 mm, and RMS cannot be below the mean for one error sample. **That objection was wrong and is withdrawn.** The two columns are different statistics over different quantities, as the benchmark's own gate comments state:

- `Multi-Chart Mean` = mean of the **3-D Euclidean error norm**, `mean(‖x̂ − x‖₂)` = 1.9632 mm.
- `Multi-Chart RMS` = **per-axis RMS**, `sqrt(mean(err²))` over all components = 1.2158 mm.

The corresponding 3-D RMS is `√3 × 1.2158 = 2.1058 mm`, which restores `mean 1.9632 ≤ RMS 2.1058`. The ratio 1.9632 / 1.2158 = 1.6147 lies between the isotropic-Gaussian value √(8/π) ≈ 1.5958 and the uniform-cube value ≈ 1.6638, as expected for near-isotropic quantisation error.

The independent verifier's 2.0733 mm at 10 m is a **3-D RMS**, not a per-axis RMS, and is therefore consistent with 2.1058 mm rather than with 1.2158 mm. Integrating binary16 round-to-nearest variance over the binades of a 10 m shell gives an analytical 3-D RMS of 2.0794 mm, matching the verifier to 0.006 mm.

**What must still be fixed.** The receipt's summary header drops the qualifiers the code carries. Table 4.1 must print `mean 3-D error (mm)` and `per-axis RMS (mm)`, and should add the 3-D RMS column, so that a reader cannot misread the two numbers as the same statistic.

## 5. Test-suite claims

| ID | Claim | Value | Receipt | Tier | Scope and non-claim |
| :-- | :-- | :-- | :-- | :-- | :-- |
| `T-01` | Full candidate suite, historical | **290 passed in 121.58 s**; pytest 9.2.0, Python 3.12.13, darwin, plugin `anyio-4.16.0`, rootdir `PRIVATE-PHASES13-15` | `R-recheck` | hardware-benchmarked | Historical, 2026-12-15 20:18; superseded by `T-07`. See `T-05`. |
| `T-02` | Full candidate suite, later configuration | **348 passed in 119.61 s**; plugins `anyio` + `asyncio`, Thor site-packages appended | `R-suite348` | hardware-benchmarked | Point-in-time, 2026-12-15 23:08. Different plugin and site-package configuration from `T-01`. |
| `T-03` | Full candidate suite, later still | **543 passed in 154.44 s**; same plugin set as `T-02` | `R-suite543` | hardware-benchmarked | Point-in-time, 2026-12-16 01:22. |
| `T-04` | First complete run failed two latency tests under host contention; both passed unchanged on an isolated rerun | 2 passed in 2.33 s | `R-fullsuite`, `R-latency` | hardware-benchmarked | Disclosed as a negative result in `FAILURE-SHOWCASE.md` §1. |
| `T-05` | The same rootdir produced different collected counts across runs | 290, then 348, then 543 items on one night; 563 on 2026-12-24 | `R-recheck`, `R-suite348`, `R-suite543`, `R-recheck-20261224` | hardware-benchmarked | The candidate tree grew and the plugin configuration changed. **The counts are not comparable and must never be summed or quoted as "the" test count.** |
| `T-06` | An authoring claim that the candidate lacks modules `R-recheck` exercises is **withdrawn** | The three flagged tests — `test_alpha_earth_fetcher_live_rest_and_fallback_logging`, `test_draco_b3dm_and_material_texture_glb_decoding`, `test_live_bvh_traversal_mock_transport_session_pruning_and_copyright` — all **pass** in `R-recheck-20261224`. No file named `alpha_earth*.py` exists because that functionality lives inside existing modules; the earlier inference assumed a file-naming convention that does not hold | `R-recheck-20261224` | hardware-benchmarked | A false inference made during authoring, corrected by a fresh run. The 290-test receipt remains historical; the current tree is certified by `T-07`. |
| `T-07` | Fresh full-suite run on the current candidate tree | **563 passed in 177.37 s**, exit 0; pytest 9.2.0, Python 3.12.13, darwin, plugin `anyio-4.16.0`, rootdir `PRIVATE-PHASES13-15`; 0 collection errors, 0 failures | `R-recheck-20261224` | hardware-benchmarked | Run 2026-12-24 13:52–13:55 local on an otherwise idle host. This is the receipt that certifies the tree being published. Re-run if the candidate changes. |

---

## 6. Claims we decline to assert (`candidate`)

Each row below is a claim the architecture description implies but for which **no receipt was located**. None may appear in the public text without the `candidate` label, and none may be used as a claim limitation in any patent drafting (which is held outside this academic package and is not part of it).

Rows `U-01`..`U-12` each have a pre-registered experiment manifest in `preregistration/<ID>.yaml`, drafted from an adversarial review. **None has been run**, so every row stays `candidate` until a receipt exists. The manifests freeze protocol, metrics and falsification criteria before measurement; see `preregistration/README.md`.

| ID | Unverified claim | Why it is unverified | What would raise the tier |
| :-- | :-- | :-- | :-- |
| `U-01` | `INV-1..6` projective validator runs in under 4 ms | No validator receipt in either private tree. | A timing receipt with hardware and dtype. |
| `U-02` | 0.395/255 clean-plate parity for off-axis frustum video isolation | No clean-plate receipt located. | A parity receipt with the plate definition. |
| `U-03` | Measured off-axis collinear frustum equivalence | The Lean core (`F-08`) is pending; no measured receipt. | A measured equivalence receipt. |
| `U-04` | World-pinned stance latching with 0.80 mm slip | No receipt located. | A slip receipt. |
| `U-05` | 96 Hz social-force plus control-barrier-function avoidance | No receipt located. | A solver timing receipt. |
| `U-06` | G2 clothoids and C3 quintic minimum-jerk locomotion | No receipt located. | A kinematics receipt. **Formulation risk:** a piecewise quintic spline clamped to (x, v, a) at interior knots is C², not C³, unless jerk continuity is also enforced at the knots; the claim must be restated before it is proved. |
| `U-07` | 1,224.6 mm unpinned monocular drift A/B against the 1.067 mm lock | The pinned figure is `M-20`; the unpinned comparator was not located. | The comparator receipt. |
| `U-08` | 2D-to-3DGS colonnade collapse | No receipt located. | The experiment receipt. |
| `U-09` | EXP-02 / EXP-03 falsification reports | No receipt located. | The reports. |
| `U-10` | Sim(3) A/B falsification | No receipt located. | The A/B receipt. |
| `U-11` | 4K multi-actor video | The metric gate ran at 192x128 (`M-18`). A 1280x720, 81-frame corridor render exists in scripts but is not a metric receipt. | A 4K metric receipt. |
| `U-12` | Thin-wall (0.40 m) and arched-portal collision fidelity at sub-millimetre | `M-30` shows p99 of 733.95 mm and 2,226.875 mm on a synthetic exact-plane room. | A real-disocclusion receipt with tail statistics. |
| `U-13` | Sculta-Pipe sharding under 128 statements | No receipt located. | A sharding receipt. |
| `U-14` | UsdPhysics export | `.glb`, `.step` and `.svg` exports are receipted (`M-25`); UsdPhysics is not. | A UsdPhysics export receipt. |
| `U-15` | Frozen-geometry SH3 relighting palette | No `relight_sh3_palette.py` module exists in either private tree at authoring time. | The module and a relighting receipt. |
| `U-16` | A `physics/` package with `catwalk_physics_engine.py`, `physics_audit_gate.py`, `gaze_solver.py` | No such package exists in either private tree at authoring time. | The package path and its receipts. |
| `U-18` | Gaussian-unitary-ensemble level repulsion of the first 16–32 zeta zero ordinates | The Montgomery–Odlyzko law is asymptotic, conditional on the Riemann Hypothesis and unproved even then for the pointwise pair-correlation density, and it says nothing about a finite table of sixteen constants. The table is also not uniformly separated — see `FAILURE-SHOWCASE.md` §23. | **Nothing would raise this tier: it is an open conjecture.** The provable substitute is `F-14`, and the historical provenance is stated outside the evidence tiers. |
| `U-17` | Hong Kong territory compilers inside the phases 13–15 candidate | The `hk_*` modules exist only in `PRIVATE-CORE` (13 `hk_*` modules plus `hong_kong_ingestor.py`, `helicopter_comfy_projector.py`, `ktx2_decoder.py`). | A candidate-side receipt. |

---

## 7. Explicit non-claims

| ID | Non-claim |
| :-- | :-- |
| `N-01` | Riemann-World™ does **not** supply a newly pretrained base text-to-video foundation model. |
| `N-02` | It does **not** replace a production factor-graph LiDAR-inertial SLAM system. |
| `N-03` | It does **not** provide a trimmed parametric or NURBS CAD kernel. |
| `N-04` | It does **not** provide native MLX diffusion inference. |
| `N-05` | It does **not** provide a deployed Isaac Sim integration. |
| `N-06` | It does **not** provide a device driver. |
| `N-07` | Open-loop navigation is **not** safe: 27 wall penetrations occur before correction (`M-15`). |
| `N-08` | Field JT128 registration is **not** verified (`M-34`, `M-36`). |
| `N-09` | The 290-test receipt is historical and must not be quoted as the current suite size; the current tree is certified by `T-07`. |
| `N-10` | No 4K evidence is claimed (`U-11`). |
| `N-11` | No real-disocclusion portal performance is claimed (`M-30`). |
| `N-12` | The bridge test establishes neither physical sensor precision nor motion performance (`M-32`). |

---

## 8. Figure and table index

| Item | Content | Evidence rows |
| :-- | :-- | :-- |
| Table 1.1 | Mixed-precision state protocol — one dtype per state | no numeric claims |
| Table (unnumbered, §1.5) | Evidence tiers | §1.1 |
| Table 1.2 | Explicit non-claims | `N-01`..`N-12` |
| Table 1.3 | Comparative taxonomy (qualitative) | no numeric claims |
| Table 2.1 | Four-way geodetic ablation | `M-46` |
| Table 2.2 | Handoff and corridor summary | `M-05`..`M-10` |
| Table 2.3 | Representation precision and the cache-identity control | `M-01`..`M-04`, `M-16`, `M-17`, `M-45` |
| Table 3.1 | Scene graph and stage gates | `M-24`, `M-25`, `M-26`, `F-20` |
| Table 4.1 | Positional-encoding sidelobes, diagonal and axial | `M-11`, `M-12` |
| Table 4.2 | Cayley drift and energy, with the float64 verifier control | `M-13`, `M-14`, `M-44`, `F-05`, `F-11`, `F-17` |
| Table 5.1 | Huber scale-lock with anchor statistics | `M-20`, `M-21` |
| Table 5.2 | Metric dimension gates at 192x128 | `M-18`, `M-19`, `M-22`, `M-23` |
| Table 6.1 | Model, data and compute accounting (incomplete) | none |
| Tables (unnumbered, §6.3) | Component ablations, synthetic-fixture block and physical-capture block, never pooled | `M-27`, `M-28`, `M-30`, `M-32`, `M-35`, `M-36`; `M-33`, `M-34`, `M-37` |
| Table 6.2 | Failure ledger | `FAILURE-SHOWCASE.md` |
| Appendix A table | Notation used in Chapters 1–7 | no numeric claims |
| Appendix B table | Lean theorem ledger (abridged) | `F-01`..`F-21` |
| Appendix C table | What the reader can check from the public repository | §2.3, §2.4, §4 |
| Appendix D table | The twelve pre-registered protocols, none run | `U-01`..`U-12` |
| Figure 2.1 | Four-way geodetic ablation on log-log axes, written from the M-46 receipt | `M-46` |

Figure 2.1 is written by `verifier/plot_geodetic_ablation.py`, which re-derives the ablation
table and refuses to write the figure unless the SHA-256 of that table equals the published
`M-46` receipt (`0b2702ab…9149`). The figure's own SHA-256 is
`bb32f858c8ac0b16549c199c2142c2c02e6aa7509bbcd8efa433b3ed5ede6136`. All rows are
`SYNTHETIC_FIXTURE`. No other figure exists in v1.0.0.

---

## 9. What would change a tier

- A formal row is `formally-proved` only when `sh sample/check.sh` passes on the published file and the theorem statement is recorded here verbatim. If the proof file changes, the row returns to unverified until the check is re-run.
- A `candidate` row becomes `hardware-benchmarked` only when a receipt path, its SHA-256 and its scope note are added to §2.4 and §4.
- A `hardware-benchmarked` row is **demoted** if the tree changes such that the receipt can no longer be reproduced. Re-run `T-07` if the candidate changes.

---

*Evidence register of the academic package. Nothing in this file is legal advice; patent, trademark and licensing questions are for review by qualified counsel.*
