# Toolchain and Verification Scope

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

## Toolchain

- **Proof assistant:** Lean 4, toolchain `leanprover/lean4:v4.36.0`, invoked
  through elan.
- **Imports:** `import Std` only (Lean 4 core). There is **no Mathlib**
  dependency and no Mathlib cache is needed.
- **Arithmetic:** exact `Rat` arithmetic throughout. No `Float` appears in any
  theorem statement or proof.
- **Forbidden-token scan:** `sample/check.sh` scans
  `sample/RiemannWorldProofs.lean` for unfinished-proof and escape tokens
  before reporting success.
- **Kernel dependency audit (performed during authoring):** every public
  theorem depends only on Lean's three standard foundation principles
  (`propext`, `Classical.choice`, `Quot.sound`). There are no custom
  declarations of logical assumptions in the file.
- **Network:** neither the checker nor the proof file accesses the network.
- **Local files:** `sample/RiemannWorldProofs.lean` (the proof slice),
  `sample/check.sh` (the checker), `TOOLCHAIN.md` (this document).

## Commands

From the repository root:

```sh
sh sample/check.sh
```

The script:

1. looks for elan at `$HOME/.elan/bin/elan`; when elan is present it checks
   that `leanprover/lean4:v4.36.0` is installed and uses it; otherwise it
   falls back to `lean` on `PATH` (with a warning); if neither exists it
   exits non-zero with an error;
2. prints the Lean version actually used;
3. runs Lean on `sample/RiemannWorldProofs.lean`;
4. scans the source for forbidden tokens and fails if any is present;
5. prints `OK: 0 sorry` and exits 0 only if all previous steps succeed.

Direct invocation when elan is installed:

```sh
"$HOME/.elan/bin/elan" run leanprover/lean4:v4.36.0 lean sample/RiemannWorldProofs.lean
```

The default `lean` on some machines is a different version (for example
v4.24.0), so the script pins v4.36.0 explicitly. The expected toolchain must
already be installed locally; the script never downloads it.

## What IS machine-checked

All declarations live in namespace `RiemannWorld` in
`sample/RiemannWorldProofs.lean`.

### Pillar 1 — Radial contraction profile over `Rat`

`phi r0 r = if r ≤ r0 then r / r0 else 2 - r0 / r` and
`phiInv r0 u = if u ≤ 1 then r0 * u else r0 / (2 - u)`.

- `phi_seam_value`: for `r0 ≠ 0`, `phi r0 r0 = 1`.
- `phiInv_phi`: for `r0 > 0` and every `r`, `phiInv r0 (phi r0 r) = r`.
- `phi_phiInv`: for `r0 > 0` and every `u < 2`,
  `phi r0 (phiInv r0 u) = u`.
- `phi_nonneg`, `phi_lt_two`, `phiInv_nonneg`: for `r0 > 0`, the profile
  maps nonnegative radii into `[0, 2)`, and `phiInv` maps `[0, 2)` into
  `[0, ∞)`. Together with the two round trips this gives the explicit
  two-sided inverse on the stated domains.
- `phi_mono`: for `r0 > 0` and `r1 ≤ r2`, `phi r0 r1 ≤ phi r0 r2`
  (proved on all of `Rat`, hence in particular on `[0, ∞)`).
- `phi_seam_branches_agree`: for `r0 ≠ 0`, `r0 / r0 = 2 - r0 / r0`.
- `phi_seam_deriv_agree`: for `r0 ≠ 0`, `1 / r0 = r0 / (r0 * r0)`; the
  two formal derivative expressions of the branches agree at `r = r0`.

### Pillar 2 — 2×2 Gram-form closure over `Rat`

- `Mat2.gram_transpose_eq`: for every 2×2 rational matrix `L`,
  `(L Lᵀ)ᵀ = L Lᵀ`.
- `Mat2.congruence_gram`: for all 2×2 rational matrices `J`, `L`,
  `J (L Lᵀ) Jᵀ = (J L)(J L)ᵀ`.
- Supporting lemmas: `Mat2.transpose_mul` and `Mat2.mul_assoc`.

### Pillar 3 — Cayley norm conservation and Minkowski hyperboloid invariant

A 3-vector `Vec3` and the 3-parameter skew generator `Skew3`, representing
`[[0, a12, a13], [-a12, 0, a23], [-a13, -a23, 0]]`, are defined over `Rat`.

- `Skew3.dot_mulVec_self_eq_zero`: `w · (A w) = 0` for every `w`
  (the defining quadratic-form property of the skew generator).
- `cayley_core_norm_conservation`: if `y - z = h • A (y + z)`, then
  `y₁² + y₂² + y₃² = z₁² + z₂² + z₃²`.
- `cayley_step_norm_conservation`: if `G` is an explicit right inverse of
  `I - (dt / 2) A` (hypothesis: `∀ u, (I - (dt / 2) A)(G u) = u`), then
  `y = G ((I + (dt / 2) A) z)` satisfies
  `y₁² + y₂² + y₃² = z₁² + z₂² + z₃²`.
- `minkowski_hyperboloid_invariant`: for `x0, K : Rat` and `xs : Vec3`,
  `x0 * x0 = xs · xs + K` implies `-(x0 * x0) + xs · xs = -K`.

### Pillar 5 — Projective horizon ratio and shifted-crop frustum equivalence

`projectV f cy Y Z = cy + f * Y / Z`.

- `horizon_ratio_depth`: for nonzero `f`, `Y`, `Z1`, `Z2`,
  `Z1 / Z2 = (projectV f cy Y Z2 - cy) / (projectV f cy Y Z1 - cy)`.
- `horizon_offset_ratio`: under the same hypotheses,
  `(projectV f cy Y Z1 - cy) / (projectV f cy Y Z2 - cy) = Z2 / Z1`.
- `horizon_ratio_crop_shift_invariant`: for a nonzero vertical scale `a` and
  any shift `s`, the ratio formed from the transformed rows and principal row
  `(a * v + s) - (a * cy + s)` is unchanged and still equals `Z2 / Z1`.
- `Mat3.kRoi_eq_sCrop_mul_kMaster`: with
  `K_master = [[f, 0, cx], [0, f, cy], [0, 0, 1]]`,
  `S_crop = [[s, 0, -ox], [0, s, -oy], [0, 0, 1]]`, and
  `K_roi = [[s f, 0, s cx - ox], [0, s f, s cy - oy], [0, 0, 1]]`, we have
  `K_roi = S_crop * K_master` over `Rat`.
- `Mat3.frustum_crop_equivalence`: for every 3×3 rational matrix `R` and all
  rational parameters, `K_roi * R = S_crop * (K_master * R)`.

## What is NOT machine-checked (core-only slice)

The bullets below describe `sample/` only. The Mathlib layer in `sample-mathlib/`
discharges several of them — see "Mathlib layer (delivered)" at the end of this file.

- **Real-analytic C¹ over ℝ:** no topology, continuity, differentiability,
  derivative operator, or C¹-diffeomorphism claim over ℝ is formalized. The
  seam results are algebraic identities over `Rat`: the branch values agree
  and the two formal derivative expressions agree. No derivative is computed by
  a differentiation theorem.
- **The full three-dimensional contraction map:** only the scalar radial factor
  `phi` over `Rat` is proved. The map
  `x ↦ phi r0 ‖x‖ · (x / ‖x‖)`, its value at `x = 0`, norms, the open ball
  topology, and the three-dimensional inverse are not formalized.
- **Positive-definiteness:** not even at 2×2 is `xᵀ Σ x > 0` for nonzero `x`
  proved. The file proves symmetry of `L Lᵀ` and the Gram-form congruence
  identity `J (L Lᵀ) Jᵀ = (J L)(J L)ᵀ` only. It does not cover 3×3 or n×n
  matrices, the Log-Cholesky parameterization, the AIRM geodesic, full-rank or
  Jacobian-determinant conditions, or positive-definiteness over ℝ.
- **Cayley invertibility and matrix operator:** the file does not prove that
  `I - (dt / 2) A` is invertible; the right inverse `G` is an explicit
  hypothesis. It does not construct a matrix inverse, define the matrix Cayley
  operator `U(dt) = (I - ½ dt A)⁻¹ (I + ½ dt A)`, prove `Uᵀ U = I`, or
  cover the 32-dimensional/product-manifold flow, port-Hamiltonian terms, or
  finite-precision drift.
- **The 32-dimensional hyperboloid:** only the scalar algebraic level identity
  for a three-component spatial vector `xs : Vec3` over `Rat` is proved.
  There is no 32-dimensional `L_K^{32}` manifold, no Lorentz form on
  `ℝ^{1,32}`, no hyperbolic distance, no entailment cone, and no scene-graph
  hierarchy.
- **The full matrix frustum identity:** the 3×3 matrix identity proved is the
  shifted-crop case with the specific sparse forms of `K_master`, `S_crop`,
  and `K_roi` above, with `R` an arbitrary 3×3 rational matrix. Not proved:
  general off-axis frustum equivalence with independent ROI intrinsics, skew or
  anisotropic scaling, arbitrary resampling, a physical rotation constraint on
  `R`, lens distortion, nonlinear warps, or equivalence of ray cones and
  visibility.
- **Projective scaffold:** the horizon results are scalar and assume a level
  pinhole camera without distortion. Vanishing points, two-point perspective
  scaffolds, the `INV-1..6` validator, multi-actor synthesis, and clean-plate
  unmixing are not formalized.
- **Measurements and systems:** no benchmark number, floating-point behavior,
  runtime, model, engine, or dataset claim is inside this sample.

## Original Mathlib upgrade plan (partly delivered)

This plan was written before the Mathlib layer existed. Mathlib was not available
during the first authoring pass; the layer described at the end of this file was added
on 2026-12-24 and delivers these items in part. With a Mathlib version compatible with Lean
4.36.0 (declaration names are indicative and may differ by version), the
following strengthenings become natural:

1. **Pillar 1 analytic theorem.** Using `Mathlib.Analysis.Calculus`
   (`HasDerivAt`, `ContDiffAt`, `ContDiff`) over `ℝ`, define
   `φ r0 r` by the same two branches, prove continuity and differentiability
   at `r = r0`, identify the one-sided derivatives `1 / r0` and
   `r0 / r0²`, and prove `C¹` (even `C^∞` away from `0`) regularity across
   the seam. Lift to `ℝ³` via `x ↦ φ r0 ‖x‖ • x` (with the continuous
   extension at `0`), prove a global bijection/diffeomorphism onto
   `{u : ℝ³ | ‖u‖ < 2}` with the explicit inverse, and compute the derivative
   operator at `‖x‖ = r0`.
2. **Pillar 2 SPD theorem.** Using `Mathlib.LinearAlgebra.Matrix`
   (`PosDef`, `IsHermitian`, `det`), prove for lower-triangular `L` with
   positive diagonal that `Σ = L Lᵀ` is positive definite at 2×2, 3×3 and
   n×n; for invertible `J`, prove `J Σ Jᵀ = (J L)(J L)ᵀ` and that it is
   positive definite; connect this to the Log-Cholesky parameterization and the
   Jacobian pushforward `J_φ Σ J_φᵀ`.
3. **Pillar 3 real and 32-dimensional theorems.** Represent `A` as a 3×3
   matrix over `ℝ` with `Aᵀ = -A`, prove `wᵀ A w = 0`, prove
   `I - (dt / 2) A` is invertible for every real `dt` (for example via an
   explicit inverse formula or a determinant computation), define `U(dt)`,
   and prove `Uᵀ U = I` and hence `‖U z‖₂ = ‖z‖₂`. Define the Minkowski
   form on `ℝ × ℝ^32` and prove the hyperboloid level invariance and the
   equivalence `x0² = ‖xs‖² + K ↔ -x0² + ‖xs‖² = -K`; optionally extend to
   `SE(3)^K` product manifolds and the full flow.
4. **Pillar 5 full projective theorem.** Over `ℝ` with
   `Mathlib.LinearAlgebra.Matrix`, formalize homogeneous pinhole projection,
   the horizon-ratio invariance for arbitrary vertical affine maps, and general
   collinear off-axis frustum equivalence for invertible `K_master`, `K_roi`
   and a rotation `R ∈ SO(3)`: `K_roi R = S_crop K_master R`, including
   independent ROI intrinsics and a ray-direction collinearity statement.
5. **Tactics.** Replace the core `grind` and explicit AC rewrites with
   Mathlib's `ring`, `field_simp`, `positivity`, and `linarith` where
   convenient. The present file already checks in core Lean 4.36.0.

Even with Mathlib, the private production engine, its models and datasets,
and hardware benchmark receipts remain outside this public proof slice.

## Mathlib layer (delivered)

`sample-mathlib/` was added on 2026-12-24 and is verified: `sh sample-mathlib/check.sh`
prints `OK: 0 sorry` and exits 0 on Lean 4.36.0 with Mathlib `v4.36.0` (commit
`fc4f59e5`), nine modules with 207 theorems and 88 lemmas. All 295 declarations
were audited with `#print axioms` and depend only on `propext`, `Classical.choice` and
`Quot.sound`. It proves, over the reals:

- **Pillar 1** — `contDiff_phi : ContDiff ℝ 1 (phi r0)`, `continuous_phi`,
  `hasDerivAt_phi_seam`, `continuous_deriv_phi`, `differentiable_phi`,
  `strictMonoOn_phi`, `phiInv_phi`, `phi_phiInv`, plus `continuous_radial` and
  `norm_radial_lt_two` for the three-dimensional map.
- **Pillar 2** — `gram_posDef : (L * Lᵀ).PosDef` for `L.det ≠ 0`,
  `congruence_posDef`, `congruence_gram_posDef`, `gram_isHermitian`, at arbitrary
  finite `n`.
- **Pillar 3** — `cayley_transpose_mul_self : (cayleyU n dt A)ᵀ * cayleyU n dt A = 1`,
  `cayley_mul_transpose_self`, `cayley_inv_eq_transpose`,
  `cayley_dotProduct_preserved`, with invertibility discharged by
  `one_sub_smul_skew_det_ne_zero`.
- **Pillar 4** — `hyperboloid_invariant_fin`, `hyperboloid_level_iff_fin` at arbitrary
  dimension, and `lorentz_boost_invariant` for a single-axis boost.
- **Pillar 5** — the horizon-ratio identities over ℝ, `frustum_crop_equivalence_real`,
  and the general affine crop `frustum_affine_equivalence` with `det_affineCrop`.

A third module, `RiemannWorldEncoding.lean`, is built as part of the same target. It proves
`linearIndependent_rat_log_primes`, the injectivity of a two-log-prime rotary encoding
against the periodicity of power-of-two Fourier features, and the separable axial-floor
identity `C(x, e_a Δ) = 2/3 + (1/3)·corr1D`, together with `axial_ge_two_thirds` and the
rational check `2/3 + (1/3)·0.2003 = 22003/30000 ≈ 0.7334`.

A fourth module, `RiemannWorldRadial3D.lean`, proves the three-dimensional contraction is a
C¹ diffeomorphism onto `B_2(0)`: `contDiff_radial`, `contDiffOn_radialInv`,
`hasFDerivAt_radial` at every point with the corrected Jacobian closed form, the
`radialHomeomorph` packaging, and `not_contDiffAt_two_radial`.

A fifth module, `RiemannWorldFrustum.lean`, proves the ideal-pinhole frustum geometry: depth
invariance under the ROI crop, ROI-to-master ray correspondence, the level-sensor
vanishing-point theorem, and the **negative** shift-lens result that a pitched camera keeps a
finite vertical vanishing point regardless of `c_y`, together with the rectification
homography that removes it.

A sixth module, `RiemannWorldCayleyIter.lean`, proves k-step closure of the Cayley step in
SO(n), time symmetry, non-expansiveness of the Cayley denominator, and the backward-error
bounds `|‖z̃_{j+1}‖ − ‖z̃_j‖| ≤ ‖r_j‖` and `|‖z_k‖ − ‖z_0‖| ≤ Σ_j ‖r_j‖`. These bound how
solver residuals accumulate without modelling IEEE arithmetic.

A seventh module, `RiemannWorldCholesky.lean`, proves the log-Cholesky parameterisation as the
equivalence `(Fin 6 → ℝ) ≃ {S : Matrix (Fin 3) (Fin 3) ℝ // S.PosDef}`, together with
uniqueness of the positive-diagonal lower-triangular factor and the functoriality and
positivity-preservation of the covariance pushforward.

An eighth module, `RiemannWorldSPDCurve.lean`, proves the affine-invariant curve
`S0^{1/2} exp(t S0^{-1/2} V S0^{-1/2}) S0^{1/2}` stays positive-definite, starts at `S0`, has
derivative `V` at `0`, is time-reversal symmetric and is congruence-equivariant. It does not
formalise the metric, the distance or length minimisation.

A ninth module, `RiemannWorldLorentz.lean`, makes the hyperboloid a metric space with the
`arcosh` distance (including the triangle inequality) and proves that the entailment cones
form a preorder on the domain `κ ≤ ‖x_s‖`, where the half-aperture is defined.

A tenth module, `RiemannWorldCFM.lean`, proves the conditional-flow-matching trajectory
identity componentwise: on the sphere (away from the antipodal cut locus), on the hyperboloid
(with no cut-locus restriction), and on SO(3) as a left-trivialised body-velocity identity
for rotation angle below π, together with the product statement. It is ambient kinematics
only: no manifold or chart construction and no measure-theoretic objective equivalence.

**Still not proved, even with Mathlib.** The three-dimensional contraction is now proved to
be a C¹ diffeomorphism onto `B_2(0)` with an explicit Fréchet derivative everywhere and
`¬C²` at a seam point; `¬C²` at every seam point and `C^{1,1}` regularity are not proved. No Log-Cholesky parameterisation, manifold metric or Jacobian
pushforward identification is formalised. The 32-dimensional product manifold, the
port-Hamiltonian term, multi-step Cayley composition and finite-precision behaviour
are not formalised. The hyperboloid manifold, hyperbolic distance, entailment cones
and scene-graph hierarchy are not formalised, and only a single-axis boost is
covered. No ray-cone or visibility equivalence, physical constraint on `R`, lens
distortion or nonlinear warp is proved.

**Cache and disk.** The layer depends on Mathlib and is not vendored. A first run
needs `lake update && lake exe cache get` with network access and about 7 GB of
disk; afterwards the check replays in roughly ten seconds. `.lake/` is git-ignored
and must never be committed or archived.

## Independent kernel replay (optional)

`scripts/replay_check.py` replays both proof layers through `leanchecker`, which
re-checks every declaration and every transitive import in a fresh environment
instead of trusting the compiled `.olean` files. It is **not** part of `check.sh`,
`verify-fast`, `verify-full` or CI, because the Mathlib replay re-checks all of
Mathlib.

| Layer | Command | Measured on the authoring machine |
| :-- | :-- | :-- |
| Core-only (53 theorems, no Mathlib) | `leanchecker --fresh RiemannWorldProofs` | under a minute, including the `.olean` build |
| Mathlib (207 theorems + 88 lemmas) | `lake env leanchecker --fresh RiemannWorldMathlib` | about 24 minutes |

Run it with `make verify-replay` or `python3 scripts/replay_check.py`
(`--core-only` skips the slow layer). On 2026-12-25 both layers replayed with exit
status 0, and a control run against a nonexistent module failed with exit status 1,
which confirms the tool was really checking. This is a point-in-time result, not a
continuously verified property: CI does not run it.


