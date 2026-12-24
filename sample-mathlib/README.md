# Riemann-World — Mathlib Proof Layer

Author of record: Kin Cheong Yim, Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

`sample-mathlib/` is a second, stronger Lean 4 proof layer over `ℝ`, built on
Mathlib. It accompanies the core-only exact-rational proof slice in `sample/`,
which is not modified by this directory and remains checked independently by
`sh sample/check.sh`. This layer covers the analytic, positive-definite,
Cayley, arbitrary-dimension hyperboloid and projective strengthenings recorded
in `TOOLCHAIN.md`.

## Pinned toolchain

- **Lean:** `leanprover/lean4:v4.36.0` via elan (`lean-toolchain`).
- **Mathlib:** tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (resolved in `lake-manifest.json`).
- **Imports:** `import Mathlib` in `RiemannWorldMathlib.lean`.
- **Namespace:** all declarations are in `RiemannWorldMathlib`.

## Files

- `RiemannWorldMathlib.lean` — definitions and theorems for Pillars 1–5.
  Every theorem has a doc comment stating what it proves and what it does not
  prove.
- `lakefile.toml` — Lake package `RiemannWorldMathlib` requiring Mathlib
  `v4.36.0`.
- `lean-toolchain` — pins Lean `leanprover/lean4:v4.36.0`.
- `lake-manifest.json` — resolved dependency revisions.
- `check.sh` — POSIX `sh` checker for this layer.
- `README.md` — this document.
- `.gitignore` — excludes `.lake/`; Mathlib is not vendored and the prebuilt
  Mathlib cache lives under `.lake/`.

## Checking

From the repository root:

```sh
sh sample-mathlib/check.sh
```

The script changes into its own directory, prefers `$HOME/.elan/bin` on
`PATH` when present, prints the pinned toolchain, the Lean version actually
used and the Mathlib tag/commit actually present under
`.lake/packages/mathlib`, scans `*.lean` for unfinished-proof and escape
tokens, runs `lake build`, and prints `OK: 0 sorry` and exits 0 only if every
step succeeds. Once the dependency and its prebuilt cache are present under
`.lake/`, the check uses no network access.

First-time setup on a fresh checkout (once, with network access):

```sh
cd sample-mathlib
lake update
lake exe cache get
cd ..
```

## What is machine-checked

All declarations live in namespace `RiemannWorldMathlib`.

### Pillar 1 — Radial contraction profile over `ℝ` and continuity in `ℝ³`

Definitions: `phi`, `phiInv`, `radial`.

- `phi_seam_value`: for `r0 ≠ 0`, `phi r0 r0 = 1`.
- `phi_nonneg`, `phi_lt_two`, `phiInv_nonneg`: for `r0 > 0`, `phi` maps
  nonnegative radii into `[0, 2)`, and `phiInv` maps `[0, 2)` into
  `[0, ∞)`.
- `phiInv_phi`, `phi_phiInv`: for `r0 > 0`, `phiInv r0 (phi r0 r) = r` for
  every real `r`, and `phi r0 (phiInv r0 u) = u` for every `u < 2`; an
  explicit two-sided inverse on the stated domains.
- `continuous_phi`: `phi r0` is continuous on all of `ℝ`, including across
  the seam `r = r0`.
- `hasDerivAt_phi_seam`: at `r = r0` the profile has derivative `1 / r0`.
- `hasDerivAt_phi`, `deriv_phi`: everywhere the derivative is `1 / r0` on
  `(-∞, r0]` and `r0 / r²` on `(r0, ∞)`.
- `continuous_deriv_phi`, `differentiable_phi`, `contDiff_phi`: the profile
  is differentiable everywhere and is `C¹` on `ℝ`.
- `strictMonoOn_phi`, `monotoneOn_phi`: strictly increasing (hence monotone)
  on `[0, ∞)`.
- `continuousOn_phiInv`: `phiInv r0` is continuous on `(-∞, 2)`, including
  at its branch point `u = 1`.
- `radial_eq_phi_smul`, `continuous_radial`: on `EuclideanSpace ℝ (Fin 3)`
  the piecewise radial map `radial r0` equals
  `(phi r0 ‖x‖ / ‖x‖) • x` and is continuous on all of `ℝ³`.
- `norm_radial`, `norm_radial_lt_two`: `‖radial r0 x‖ = phi r0 ‖x‖ < 2` for
  every `x`, so the map lands in the open ball of radius `2`.

### Pillar 2 — Positive-definite Gram forms and congruence over `ℝ`

All results are for arbitrary finite dimension `n` and real `n × n` matrices.

- `gram_isHermitian`: `L * Lᵀ` is Hermitian for every `L`.
- `gram_dotProduct`: `xᵀ (L Lᵀ x) = (Lᵀ x)ᵀ (Lᵀ x)`.
- `transpose_mulVec_ne_zero`: if `L.det ≠ 0` and `x ≠ 0`, then
  `Lᵀ *ᵥ x ≠ 0`.
- `gram_posDef`: if `L.det ≠ 0`, then `L * Lᵀ` is `Matrix.PosDef`.
- `congruence_gram`: `J (L Lᵀ) Jᵀ = (J L)(J L)ᵀ`.
- `congruence_posDef`: if `J.det ≠ 0` and `S` is positive definite, then
  `J S Jᵀ` is positive definite.
- `congruence_gram_posDef`: if `J.det ≠ 0` and `L.det ≠ 0`, then
  `J (L Lᵀ) Jᵀ` is positive definite.

### Pillar 3 — Cayley unitarity over `ℝ`

Definition: `cayleyU n dt A = (1 - (dt / 2) • A)⁻¹ * (1 + (dt / 2) • A)`.
All results are for arbitrary finite `n`, real `dt`, and a real `n × n`
matrix `A` with `Aᵀ = -A`.

- `skew_dotProduct_mulVec_self`: `v ⬝ᵥ (A *ᵥ v) = 0`.
- `transpose_one_sub_smul_skew`: `(1 - (dt / 2) • A)ᵀ = 1 + (dt / 2) • A`.
- `one_sub_smul_skew_det_ne_zero`,
  `one_add_smul_skew_det_ne_zero`: both factors have nonzero determinant and
  are invertible, discharging the invertibility hypothesis left open by the
  core layer.
- `cayley_transpose_mul_self`: `U(dt)ᵀ * U(dt) = 1`.
- `cayley_mul_transpose_self`: `U(dt) * U(dt)ᵀ = 1`.
- `cayley_inv_eq_transpose`: `U(dt)⁻¹ = U(dt)ᵀ`.
- `cayley_dotProduct_preserved`: `(U v)ᵀ (U v) = vᵀ v` for every
  `v : Fin n → ℝ`.

### Pillar 4 — Hyperboloid invariant in arbitrary dimension

Definitions: `minkowskiNormSq`, `boostForm`, `lorentzBoost`.

- `hyperboloid_invariant_fin`: for every finite `n`, if
  `x0 ^ 2 = ∑ i, xs i ^ 2 + K`, then
  `-x0 ^ 2 + ∑ i, xs i ^ 2 = -K`.
- `hyperboloid_level_iff_fin`: the two algebraic forms of the level equation
  are equivalent for every finite `n`.
- `lorentz_boost_invariant`: for every finite `n`, rapidity `t` and
  `(x0, x1, rest) : ℝ × ℝ × (Fin n → ℝ)`, the Minkowski quadratic form is
  unchanged by a Lorentz boost mixing `x0` and `x1` by `cosh t` and
  `sinh t` and leaving the remaining `n` spatial coordinates fixed.

### Pillar 5 — Projective horizon ratio and general frustum factorization over `ℝ`

Definitions: `projectV`, `kMaster`, `sCrop`, `kRoi`, `affineCrop`,
`kRoiAffine`.

- `horizon_ratio_depth_real`, `horizon_offset_ratio_real`: for nonzero
  `f, Y, Z1, Z2`, the pinhole row offset `projectV f cy Y Z - cy` satisfies
  `Z1 / Z2 = (v2 - cy) / (v1 - cy)` and
  `(v1 - cy) / (v2 - cy) = Z2 / Z1`.
- `horizon_ratio_crop_shift_invariant_real`: for a nonzero vertical scale
  `a` and any shift `s`, forming the ratio from `a * v + s` and the shifted
  horizon row `a * cy + s` leaves the ratio equal to `Z2 / Z1`.
- `kRoi_eq_sCrop_mul_kMaster`: `K_roi = S_crop * K_master` as `3 × 3`
  real matrices.
- `frustum_crop_equivalence_real`: for every real `3 × 3` matrix `R`,
  `K_roi * R = S_crop * (K_master * R)`.
- `kRoiAffine_eq_affineCrop_mul_kMaster`,
  `frustum_affine_equivalence`: the same factorization and frustum identity
  for a general affine crop with anisotropic scaling, skew and translation:
  `K_roi_affine = affineCrop * K_master` and
  `K_roi_affine * R = affineCrop * (K_master * R)` for every real `3 × 3`
  matrix `R`.
- `det_affineCrop`, `affineCrop_det_ne_zero`: the affine crop determinant is
  `a * d - b * c`, so it is nonzero (hence invertible) whenever
  `a * d - b * c ≠ 0`.

## Validation summary

- `sh sample-mathlib/check.sh` from the repository root passes and prints
  `OK: 0 sorry` with exit code 0.
- Kernel dependency audit was run during authoring on a temporary scratch file
  (not part of this directory): `#print axioms` for all 47 theorems reported
  only `[propext, Classical.choice, Quot.sound]`. No custom logical
  assumptions or unfinished proofs are declared in `RiemannWorldMathlib.lean`.
- The core `sh sample/check.sh` still passes on the untouched `sample/`
  directory.

## What is NOT machine-checked

- **Pillar 1 (three-dimensional global geometry):** not proved are
  surjectivity of `radial r0` onto the open ball of radius `2`, the explicit
  three-dimensional inverse map and its continuity or differentiability, a
  `C¹` diffeomorphism theorem in dimension three, or the derivative operator
  at `‖x‖ = r0`. The `C¹` result is for the scalar profile `phi r0` only,
  and no higher smoothness or real-analyticity at `0` is proved.
- **Pillar 2 (geometric interpretation):** not proved are a Log-Cholesky
  parameterization, a manifold metric, identification of a geometric Jacobian
  pushforward, or a covariance field. Positive-definiteness requires the
  stated nonzero-determinant hypotheses.
- **Pillar 3 (dynamical interpretation):** not proved are a 32-dimensional
  product-manifold flow, any port-Hamiltonian term, measure preservation,
  composition of multiple Cayley steps or finite-precision drift. Only the
  single-step algebraic operator over `ℝ` is proved.
- **Pillar 4 (Lorentz geometry):** not proved are the full Lorentz group
  action (including general multi-axis boosts and composition), transitivity,
  a manifold construction `L_K`, existence of points on the level set,
  hyperbolic distance, entailment cones or scene-graph hierarchies. Only one
  boost along one spatial axis in arbitrary finite dimension is proved.
- **Pillar 5 (projective geometry):** not proved are equivalence of ray cones
  or visibility, a physical rotation constraint on `R`, lens distortion,
  nonlinear warps, vanishing points, a multi-point projective scaffold, or any
  physical calibration claim. The affine factorization is purely algebraic.
- **Measurements and systems:** no benchmark number, floating-point behaviour,
  runtime, model, engine or dataset claim is inside this directory.
- **Evidence tiers:** this directory strengthens the proof layer only; it does
  not change the measurement or empirical evidence tiers recorded in
  `EVIDENCE-TO-CLAIM-MATRIX.md`.

## Relationship to the core `sample/` layer

The core `sample/RiemannWorldProofs.lean` uses `import Std` only and exact
`Rat` arithmetic; it is untouched. This `sample-mathlib/` layer is over `ℝ`
and Mathlib, works in arbitrary finite dimension for Pillars 2–4, proves the
analytic Pillar 1 results, discharges Cayley invertibility, and generalizes the
Pillar 5 matrix factorization to arbitrary affine crops. Mathlib itself is not
vendored: it is resolved by Lake into `.lake/`, which is git-ignored.

## Attribution and licensing

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0, authoring date 2026-12-24.
See the repository-level licence documents for the applicable terms.
