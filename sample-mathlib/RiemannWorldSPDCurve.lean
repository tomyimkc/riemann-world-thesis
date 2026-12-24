import Mathlib

/-!
# Riemann-World — The affine-invariant SPD curve

Author of record: Kin Cheong Yim, Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This module is self-contained (it imports only Mathlib) and defines the
kinematic affine-invariant curve on the symmetric positive-definite cone,

    spdCurve S0 V t := S0^{1/2} * exp (t * (S0^{-1/2} * V * S0^{-1/2})) * S0^{1/2},

and proves four elementary properties of it:

1. `spdCurve_posDef`: the curve stays positive definite for every real time `t`.
2. `spdCurve_zero`: at time zero the curve is `S0`.
3. `hasDerivAt_spdCurve_zero`: the velocity at time zero is `V`.
4. `spdCurve_congruence`: the curve is equivariant under `S ↦ G * S * Gᵀ`
   and `V ↦ G * V * Gᵀ` for invertible `G`.
5. `spdCurve_neg_time`: time reversal `spdCurve S0 (-V) t = spdCurve S0 V (-t)`.

## Square-root construction

The symbols `S0^{1/2}` and `S0^{-1/2}` are the positive-definite square root
and its inverse. They are built from Mathlib's continuous functional calculus
for Hermitian matrices (`CFC.sqrt`, i.e. the continuous functional calculus
applied to `NNReal.sqrt`). For a positive-definite matrix the functional
calculus square root is the unique positive-definite square root; the
hypotheses needed are `S0.PosDef` (Hermitian with strictly positive quadratic
form), which supplies both Hermitian symmetry and invertibility. Off that
domain `CFC.sqrt` is still a total function but has no claimed geometric
meaning. `spdInvSqrt S` is stated directly as `(spdSqrt S)⁻¹`, and its
properties are proved from `S.PosDef`.

## Scope and non-claims

What this module proves is the kinematic and equivariance package above.
It does **not** formalise a Riemannian manifold, an affine-invariant metric,
a distance function, geodesic completeness, Riemannian length minimisation,
any statement that this curve minimises length, or any discrete numerical
integration. The minimising property is not formalised here. No statement in
this module is a numerical measurement.

All theorems are stated for real matrices of finite dimension `n`.
-/

noncomputable section

open Matrix
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace RiemannWorldSPDCurve

/-! ## Definitions -/

/-- The positive-definite square root of a real finite matrix, built from
Mathlib's continuous functional calculus via `CFC.sqrt`. This is a definition,
not a theorem; its geometric meaning as the positive-definite square root and
its inverse properties are established only under `S.PosDef` by the lemmas
below. -/
noncomputable def spdSqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  CFC.sqrt S

/-- The inverse of the positive-definite square root, defined as the matrix
inverse `(spdSqrt S)⁻¹`. This is a definition, not a theorem; for a matrix that
is not positive definite the matrix inverse carries no claimed geometric
meaning. -/
noncomputable def spdInvSqrt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (spdSqrt S)⁻¹

/-- The affine-invariant curve on the symmetric positive-definite cone:
`spdCurve S0 V t = S0^{1/2} * exp (t * (S0^{-1/2} * V * S0^{-1/2})) * S0^{1/2}`,
where `S0^{1/2}` is `spdSqrt S0` and `S0^{-1/2}` is `spdInvSqrt S0`. This is a
definition, not a theorem. It uses `NormedSpace.exp` for the matrix
exponential. No minimising property or manifold structure is attached to this
definition. -/
noncomputable def spdCurve {n : ℕ} (S0 V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  spdSqrt S0 * NormedSpace.exp (t • (spdInvSqrt S0 * V * spdInvSqrt S0)) * spdSqrt S0

/-! ## Basic properties of the square root and its inverse -/

/-- For a positive-definite matrix `S`, `spdSqrt S` is positive definite. This
proves positivity of the functional-calculus square root; it does not assert
anything about `spdSqrt S` when `S` is not positive definite. -/
lemma spdSqrt_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (spdSqrt S).PosDef := by
  have hSnn : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  have hsq : spdSqrt S * spdSqrt S = S := CFC.sqrt_mul_sqrt_self S hSnn
  have hpsd : (spdSqrt S).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  rw [hpsd.posDef_iff_det_ne_zero]
  intro hdet
  have hdetS : S.det = 0 := by
    rw [← hsq, Matrix.det_mul, hdet, zero_mul]
  exact hS.det_pos.ne' hdetS

/-- For a positive-definite matrix `S`, `spdSqrt S * spdSqrt S = S`. This proves
the square-root identity in the positive-definite domain only; it does not
state uniqueness or any property off that domain. -/
lemma spdSqrt_mul_self {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    spdSqrt S * spdSqrt S = S := by
  have hSnn : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  exact CFC.sqrt_mul_sqrt_self S hSnn

/-- For a positive-definite matrix `S`, the inverse square root `spdInvSqrt S`
is positive definite. This follows from positive definiteness of the matrix
inverse; it does not assert anything when `S` is not positive definite. -/
lemma spdInvSqrt_posDef {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (spdInvSqrt S).PosDef := by
  rw [spdInvSqrt]
  exact (spdSqrt_posDef hS).inv

/-- For a positive-definite matrix `S`, `spdSqrt S * spdInvSqrt S = 1`. This is
the right-inverse identity for the inverse square root; it does not claim a
square-root identity for non-positive-definite matrices. -/
lemma spdSqrt_mul_spdInvSqrt {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    spdSqrt S * spdInvSqrt S = 1 := by
  have hunit : IsUnit (spdSqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det (spdSqrt S)).mp (spdSqrt_posDef hS).isUnit
  simpa [spdInvSqrt] using Matrix.mul_nonsing_inv (spdSqrt S) hunit

/-- For a positive-definite matrix `S`, `spdInvSqrt S * spdSqrt S = 1`. This is
the left-inverse identity for the inverse square root; it does not claim a
square-root identity for non-positive-definite matrices. -/
lemma spdInvSqrt_mul_spdSqrt {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    spdInvSqrt S * spdSqrt S = 1 := by
  have hunit : IsUnit (spdSqrt S).det :=
    (Matrix.isUnit_iff_isUnit_det (spdSqrt S)).mp (spdSqrt_posDef hS).isUnit
  simpa [spdInvSqrt] using Matrix.nonsing_inv_mul (spdSqrt S) hunit

/-- For a positive-definite matrix `S`, `spdSqrt S` is symmetric (equal to its
transpose). This is a matrix-symmetry statement only; the subspace of
Riemannian metrics and the minimising property of the curve are not touched. -/
lemma spdSqrt_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (spdSqrt S)ᵀ = spdSqrt S := by
  have h := (spdSqrt_posDef hS).isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

/-- For a positive-definite matrix `S`, `spdInvSqrt S` is symmetric (equal to
its transpose). This is a matrix-symmetry statement only; no geometric or
minimising assertion is made. -/
lemma spdInvSqrt_transpose {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    (spdInvSqrt S)ᵀ = spdInvSqrt S := by
  have h := (spdInvSqrt_posDef hS).isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h.eq

/-! ## The main kinematic and equivariance theorems -/

/-- `spdCurve_posDef`: for positive-definite `S0` and Hermitian `V`, the curve
`spdCurve S0 V t` is positive definite for every real time `t`.

What this proves: positivity of the curve for all `t`. What it does not prove:
any statement about the curve off the positive-definite domain, any metric,
geodesic, or length-minimising property. The Hermitian hypothesis on `V` is
carried explicitly because the geodesic formula requires `V` to be symmetric;
it is used here to show the exponent is Hermitian. -/
theorem spdCurve_posDef {n : ℕ} (S0 V : Matrix (Fin n) (Fin n) ℝ)
    (hS0 : S0.PosDef) (hV : V.IsHermitian) (t : ℝ) :
    (spdCurve S0 V t).PosDef := by
  let T := spdSqrt S0
  let Ti := spdInvSqrt S0
  change (T * NormedSpace.exp (t • (Ti * V * Ti)) * T).PosDef
  have hT : T.PosDef := spdSqrt_posDef hS0
  have hTi : Ti.PosDef := spdInvSqrt_posDef hS0
  have hAherm : (Ti * V * Ti).IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_mul (A := V) (B := Ti) hV
    simpa only [hTi.isHermitian.eq] using h
  have hAt : (t • (Ti * V * Ti)).IsHermitian := by
    exact hAherm.smul (k := t) (by unfold IsSelfAdjoint; exact star_trivial t)
  have hself : IsSelfAdjoint (t • (Ti * V * Ti)) := hAt.isSelfAdjoint
  have hpos_exp : (NormedSpace.exp (t • (Ti * V * Ti))).PosDef := by
    have hcfc : cfc Real.exp (t • (Ti * V * Ti)) =
        NormedSpace.exp (t • (Ti * V * Ti)) := CFC.real_exp_eq_normedSpace_exp hself
    have hstrict : IsStrictlyPositive (NormedSpace.exp (t • (Ti * V * Ti))) := by
      rw [← hcfc]
      rw [cfc_isStrictlyPositive_iff Real.exp (t • (Ti * V * Ti))
        (by fun_prop) hself]
      intro x _hx
      exact Real.exp_pos x
    exact Matrix.isStrictlyPositive_iff_posDef.mp hstrict
  have hTunit : IsUnit T := hT.isUnit
  have hTstar : star T = T := hT.isHermitian.star_eq
  have hconj := (Matrix.IsUnit.posDef_star_right_conjugate_iff
    (x := NormedSpace.exp (t • (Ti * V * Ti))) (U := T) hTunit).mpr hpos_exp
  simpa [hTstar] using hconj

/-- `spdCurve_zero`: for positive-definite `S0`, the curve at time zero is
`S0`, for every `V` (Hermitian or not).

What this proves: the base point at `t = 0`. What it does not prove: any
statement about the curve away from `t = 0`, so no velocity or length claim is
included here. -/
theorem spdCurve_zero {n : ℕ} (S0 V : Matrix (Fin n) (Fin n) ℝ)
    (hS0 : S0.PosDef) :
    spdCurve S0 V 0 = S0 := by
  rw [spdCurve, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    spdSqrt_mul_self hS0]

/-- `hasDerivAt_spdCurve_zero`: for positive-definite `S0` and Hermitian `V`,
the curve `t ↦ spdCurve S0 V t` has derivative `V` at `t = 0`.

What this proves: the first time derivative of the matrix-valued curve at zero
only. What it does not prove: differentiability at other times, any second
derivative, any Riemannian exponential map, or any length-minimising property.
The Hermitian hypothesis on `V` is carried explicitly for consistency with the
domain of the geodesic formula. -/
theorem hasDerivAt_spdCurve_zero {n : ℕ} (S0 V : Matrix (Fin n) (Fin n) ℝ)
    (hS0 : S0.PosDef) (_hV : V.IsHermitian) :
    HasDerivAt (spdCurve S0 V) V 0 := by
  let T := spdSqrt S0
  let Ti := spdInvSqrt S0
  let A := Ti * V * Ti
  have hT : T.PosDef := spdSqrt_posDef hS0
  have hderiv_exp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • A))
      (NormedSpace.exp ((0 : ℝ) • A) * A) 0 :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  have hderiv : HasDerivAt (fun u : ℝ => T * NormedSpace.exp (u • A) * T)
      (T * (NormedSpace.exp ((0 : ℝ) • A) * A) * T) 0 :=
    ((hderiv_exp.const_mul T).mul_const T)
  have hval : T * (NormedSpace.exp ((0 : ℝ) • A) * A) * T = V := by
    have hT_right : T * Ti = 1 := spdSqrt_mul_spdInvSqrt hS0
    have hT_left : Ti * T = 1 := spdInvSqrt_mul_spdSqrt hS0
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    change T * (Ti * V * Ti) * T = V
    calc
      T * (Ti * V * Ti) * T = T * ((Ti * V * Ti) * T) := by rw [Matrix.mul_assoc]
      _ = T * (Ti * V * (Ti * T)) := by rw [Matrix.mul_assoc (Ti * V)]
      _ = T * (Ti * V) := by rw [hT_left, Matrix.mul_one]
      _ = (T * Ti) * V := by rw [Matrix.mul_assoc]
      _ = V := by rw [hT_right, Matrix.one_mul]
  have hmain : HasDerivAt (fun u : ℝ => T * NormedSpace.exp (u • A) * T) V 0 :=
    hval ▸ hderiv
  have hfun : (fun u : ℝ => T * NormedSpace.exp (u • A) * T) = spdCurve S0 V := by
    funext u
    rfl
  rw [hfun] at hmain
  exact hmain

/-- `spdCurve_neg_time`: the time-reversal symmetry
`spdCurve S0 (-V) t = spdCurve S0 V (-t)` for every real `S0`, `V`, and `t`.

What this proves: an algebraic time-reversal identity for the formula. What it
does not prove: any dynamical-system or flow interpretation, or any geometric
property beyond this formula identity. -/
theorem spdCurve_neg_time {n : ℕ} (S0 V : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    spdCurve S0 (-V) t = spdCurve S0 V (-t) := by
  unfold spdCurve
  have harg : t • (spdInvSqrt S0 * (-V) * spdInvSqrt S0) =
      (-t) • (spdInvSqrt S0 * V * spdInvSqrt S0) := by
    rw [mul_neg, neg_mul, neg_smul, smul_neg]
  rw [harg]

/-- `spdCurve_congruence`: for positive-definite `S0`, Hermitian `V`, and
invertible `G` (that is, `IsUnit G`, which over the real field is equivalent to
`G.det ≠ 0`), the curve is equivariant under the congruence action:

    spdCurve (G * S0 * Gᵀ) (G * V * Gᵀ) t = G * spdCurve S0 V t * Gᵀ.

What this proves: the algebraic congruence equivariance of the displayed
formula for every real `t`, proved by polar decomposition of `G * S0^{1/2}`
using the positive-definite square root and the orthogonality of its polar
factor. What it does not prove: that the congruence is an isometry for any
metric (no metric is formalised), nor any length-minimising or manifold
statement. The Hermitian hypothesis on `V` is carried explicitly to keep the
statement in the domain of the geodesic formula; the algebraic congruence
calculation itself does not need it. -/
theorem spdCurve_congruence {n : ℕ} (S0 V G : Matrix (Fin n) (Fin n) ℝ)
    (hS0 : S0.PosDef) (_hV : V.IsHermitian) (hG : IsUnit G) (t : ℝ) :
    spdCurve (G * S0 * Gᵀ) (G * V * Gᵀ) t
      = G * spdCurve S0 V t * Gᵀ := by
  let T := spdSqrt S0
  let Ti := spdInvSqrt S0
  let L := G * T
  let T1 := spdSqrt (G * S0 * Gᵀ)
  let H := spdSqrt (Lᵀ * L)
  let Q := L * H⁻¹
  let E := NormedSpace.exp (t • (Ti * V * Ti))
  have hT : T.PosDef := spdSqrt_posDef hS0
  have hTi : Ti.PosDef := spdInvSqrt_posDef hS0
  have hTunit : IsUnit T := hT.isUnit
  have hTunitdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det T).mp hTunit
  have hTsq : T * T = S0 := spdSqrt_mul_self hS0
  have hTsymm : Tᵀ = T := spdSqrt_transpose hS0
  have hTisymm : Tiᵀ = Ti := spdInvSqrt_transpose hS0
  have hT_right : T * Ti = 1 := spdSqrt_mul_spdInvSqrt hS0
  have hT_left : Ti * T = 1 := spdInvSqrt_mul_spdSqrt hS0
  have hGstar : star G = Gᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hS1 : (G * S0 * Gᵀ).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff
      (x := S0) (U := G) hG).mpr hS0
    rwa [hGstar] at h
  have hT1 : T1.PosDef := spdSqrt_posDef hS1
  have hT1transpose : T1ᵀ = T1 := spdSqrt_transpose hS1
  have hGunitdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hLunitdet : IsUnit L.det := by
    change IsUnit (G * T).det
    rw [Matrix.det_mul]
    exact hGunitdet.mul hTunitdet
  have hLunit : IsUnit L := (Matrix.isUnit_iff_isUnit_det L).mpr hLunitdet
  have hLT : Lᴴ = Lᵀ := Matrix.conjTranspose_eq_transpose_of_trivial L
  have hLTL : (Lᵀ * L).PosDef := by
    have h := Matrix.PosDef.conjTranspose_mul_self L
      (Matrix.mulVec_injective_of_isUnit hLunit)
    rwa [hLT] at h
  have hH : H.PosDef := spdSqrt_posDef hLTL
  have hHtrans : Hᵀ = H := spdSqrt_transpose hLTL
  have hHsq : H * H = Lᵀ * L := spdSqrt_mul_self hLTL
  have hHunitdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hHinv_H : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHunitdet
  have hH_Hinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hHunitdet
  have hHinv_trans : (H⁻¹)ᵀ = H⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hHtrans]
  have hQorth : Qᵀ * Q = 1 := by
    have hQt : Qᵀ = H⁻¹ * Lᵀ := by
      change (L * H⁻¹)ᵀ = H⁻¹ * Lᵀ
      rw [Matrix.transpose_mul, hHinv_trans]
    calc
      Qᵀ * Q = (H⁻¹ * Lᵀ) * (L * H⁻¹) := by rw [hQt]
      _ = H⁻¹ * (Lᵀ * L) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = H⁻¹ * (H * H) * H⁻¹ := by rw [← hHsq]
      _ = (H⁻¹ * H) * (H * H⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hHinv_H, hH_Hinv, Matrix.one_mul]
  have hQdet_ne : Q.det ≠ 0 := by
    intro hzero
    have hdet := congrArg Matrix.det hQorth
    rw [Matrix.det_mul, Matrix.det_one, hzero, mul_zero] at hdet
    exact zero_ne_one hdet
  have hQunitdet : IsUnit Q.det := isUnit_iff_ne_zero.mpr hQdet_ne
  have hQunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr hQunitdet
  have hQinv : Q⁻¹ = Qᵀ := Matrix.inv_eq_left_inv hQorth
  have hLL : L * Lᵀ = G * S0 * Gᵀ := by
    change (G * T) * (G * T)ᵀ = G * S0 * Gᵀ
    rw [Matrix.transpose_mul, hTsymm]
    calc
      (G * T) * (T * Gᵀ) = G * (T * T) * Gᵀ := by simp only [Matrix.mul_assoc]
      _ = G * S0 * Gᵀ := by rw [hTsq]
  have hBpd : (L * H⁻¹ * Lᵀ).PosDef := by
    have h := (Matrix.IsUnit.posDef_star_right_conjugate_iff
      (x := H⁻¹) (U := L) hLunit).mpr hH.inv
    have hLstar : star L = Lᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    rwa [hLstar] at h
  have hBB : (L * H⁻¹ * Lᵀ) * (L * H⁻¹ * Lᵀ) = G * S0 * Gᵀ := by
    calc
      (L * H⁻¹ * Lᵀ) * (L * H⁻¹ * Lᵀ)
          = L * H⁻¹ * (Lᵀ * L) * H⁻¹ * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L * H⁻¹ * (H * H) * H⁻¹ * Lᵀ := by rw [← hHsq]
      _ = L * ((H⁻¹ * H) * (H * H⁻¹)) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L * 1 * Lᵀ := by rw [hHinv_H, hH_Hinv, Matrix.mul_one]
      _ = L * Lᵀ := by rw [Matrix.mul_one]
      _ = G * S0 * Gᵀ := hLL
  have hBnonneg : 0 ≤ (L * H⁻¹ * Lᵀ) := hBpd.posSemidef.nonneg
  have hT1_eq : T1 = L * H⁻¹ * Lᵀ := by
    change spdSqrt (G * S0 * Gᵀ) = L * H⁻¹ * Lᵀ
    rw [spdSqrt]
    exact CFC.sqrt_unique hBB hBnonneg
  have hT1Q : T1 * Q = G * T := by
    change T1 * (L * H⁻¹) = G * T
    rw [hT1_eq]
    calc
      (L * H⁻¹ * Lᵀ) * (L * H⁻¹)
          = L * H⁻¹ * (Lᵀ * L) * H⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L * H⁻¹ * (H * H) * H⁻¹ := by rw [← hHsq]
      _ = L * ((H⁻¹ * H) * (H * H⁻¹)) := by simp only [Matrix.mul_assoc]
      _ = L := by rw [hHinv_H, hH_Hinv, Matrix.mul_one, Matrix.mul_one]
      _ = G * T := rfl
  have hQT1 : Qᵀ * T1 = T * Gᵀ := by
    have h := congrArg Matrix.transpose hT1Q
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose,
      hT1transpose, hTsymm] using h
  have hT1unitdet : IsUnit T1.det := (Matrix.isUnit_iff_isUnit_det T1).mp hT1.isUnit
  have hT1inv_left : T1⁻¹ * T1 = 1 := Matrix.nonsing_inv_mul T1 hT1unitdet
  have hT1invG : T1⁻¹ * G = Q * Ti := by
    calc
      T1⁻¹ * G = T1⁻¹ * (G * (T * Ti)) := by rw [hT_right, Matrix.mul_one]
      _ = T1⁻¹ * ((G * T) * Ti) := by rw [Matrix.mul_assoc]
      _ = T1⁻¹ * ((T1 * Q) * Ti) := by rw [hT1Q]
      _ = T1⁻¹ * (T1 * (Q * Ti)) := by rw [Matrix.mul_assoc]
      _ = (T1⁻¹ * T1) * (Q * Ti) := by rw [← Matrix.mul_assoc]
      _ = Q * Ti := by rw [hT1inv_left, Matrix.one_mul]
  have hT1inv_trans : (T1⁻¹)ᵀ = T1⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hT1transpose]
  have hGT1inv : Gᵀ * T1⁻¹ = Ti * Qᵀ := by
    have h := congrArg Matrix.transpose hT1invG
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hT1inv_trans, hTisymm] at h
    exact h
  have hA1 : spdInvSqrt (G * S0 * Gᵀ) * (G * V * Gᵀ) * spdInvSqrt (G * S0 * Gᵀ)
      = Q * (Ti * V * Ti) * Qᵀ := by
    change T1⁻¹ * (G * V * Gᵀ) * T1⁻¹ = Q * (Ti * V * Ti) * Qᵀ
    calc
      T1⁻¹ * (G * V * Gᵀ) * T1⁻¹
          = (T1⁻¹ * G) * V * (Gᵀ * T1⁻¹) := by simp only [Matrix.mul_assoc]
      _ = (Q * Ti) * V * (Ti * Qᵀ) := by rw [hT1invG, hGT1inv]
      _ = Q * (Ti * V * Ti) * Qᵀ := by simp only [Matrix.mul_assoc]
  have hsmul : t • (Q * (Ti * V * Ti) * Qᵀ) = Q * (t • (Ti * V * Ti)) * Qᵀ := by
    calc
      t • (Q * (Ti * V * Ti) * Qᵀ)
          = (t • (Q * (Ti * V * Ti))) * Qᵀ := by rw [Matrix.smul_mul]
      _ = (Q * (t • (Ti * V * Ti))) * Qᵀ := by rw [Matrix.mul_smul]
  have hexp_conj : NormedSpace.exp
      (t • (spdInvSqrt (G * S0 * Gᵀ) * (G * V * Gᵀ) * spdInvSqrt (G * S0 * Gᵀ)))
      = Q * E * Qᵀ := by
    change NormedSpace.exp
      (t • (spdInvSqrt (G * S0 * Gᵀ) * (G * V * Gᵀ) * spdInvSqrt (G * S0 * Gᵀ)))
      = Q * NormedSpace.exp (t • (Ti * V * Ti)) * Qᵀ
    rw [hA1, hsmul]
    have hconj := Matrix.exp_conj Q (t • (Ti * V * Ti)) hQunit
    rw [hQinv] at hconj
    exact hconj
  rw [spdCurve, spdCurve]
  change T1 * NormedSpace.exp
      (t • (spdInvSqrt (G * S0 * Gᵀ) * (G * V * Gᵀ) * spdInvSqrt (G * S0 * Gᵀ))) * T1
      = G * (T * E * T) * Gᵀ
  rw [hexp_conj]
  calc
    T1 * (Q * E * Qᵀ) * T1 = (T1 * Q) * E * (Qᵀ * T1) := by simp only [Matrix.mul_assoc]
    _ = (G * T) * E * (T * Gᵀ) := by rw [hT1Q, hQT1]
    _ = G * (T * E * T) * Gᵀ := by simp only [Matrix.mul_assoc]

end RiemannWorldSPDCurve
