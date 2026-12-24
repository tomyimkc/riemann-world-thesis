import Mathlib

/-!
# Iterated Cayley steps over `ℝ`

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This is a self-contained Mathlib companion module for the iterated-Cayley
claims of the Riemann-World proof layer. It imports only `Mathlib` and does
not depend on `RiemannWorldMathlib` or any sibling module. Everything needed
for the single step is re-proved here.

It proves:

1. Single-step structure: for a real skew-symmetric matrix `A` and real `dt`,
the Cayley denominator and numerator are invertible, the Cayley operator
`cayleyU n dt A` is orthogonal, and its determinant equals `1`.
2. `k`-step closure: every natural power `(cayleyU n dt A) ^ k` is again
orthogonal with determinant `1`.
3. Time symmetry: `cayleyU n (-dt) A = (cayleyU n dt A)ᵀ`.
4. Non-expansiveness of the Cayley denominator in the Euclidean norm.
5. A backward-error bound for an inexact step and its `k`-step sum form.
6. An exact algebraic second-order remainder identity for the Cayley operator.

Explicitly not proved here: the semigroup law `U(t₁) U(t₂) = U(t₁ + t₂)` is
false for the Cayley transform and is not stated; no analytic comparison with
`NormedSpace.exp`, no finite-precision IEEE 754 model and no product-manifold
flow is proved. `euclidNorm` is defined below as the standard Euclidean norm
transferred from `EuclideanSpace`; the ambient Pi norm on `Fin n → ℝ` is the
sup norm and is not used for the quantitative statements.

Every theorem carries a doc comment stating what it proves and what it does
not prove.
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace RiemannWorldCayleyIter

/-! ## 1. Single-step Cayley structure -/

/-- The real matrix Cayley operator
`U(dt) = (1 - (dt / 2) • A)⁻¹ * (1 + (dt / 2) • A)` for a real `n × n` matrix
`A`. This is a definition, not a theorem; the matrix inverse is total, and the
theorems below prove that both factors are invertible when `A` is
skew-symmetric. It does not itself assert invertibility, orthogonality or any
dynamical property. -/
def cayleyU (n : ℕ) (dt : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (1 - (dt / 2) • A)⁻¹ * (1 + (dt / 2) • A)

/-- Skew quadratic form: for a real `n × n` matrix `A` with `Aᵀ = -A` and every
`v : ℝⁿ`, `v ⬝ᵥ (A *ᵥ v) = 0`. What this proves: the defining quadratic-form
identity of a real skew-symmetric matrix. What it does not prove: the
invertibility of any Cayley factor, or any complex or Hermitian analogue. -/
theorem skew_dotProduct_mulVec_self (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (v : Fin n → ℝ) : v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (Aᵀ *ᵥ v) ⬝ᵥ v = -(v ⬝ᵥ (A *ᵥ v)) := by
    rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Transpose of the Cayley denominator: for a real `n × n` matrix `A` with
`Aᵀ = -A` and any real `dt`, `(1 - (dt / 2) • A)ᵀ = 1 + (dt / 2) • A`. What
this proves: the adjoint relation between the two Cayley factors. What it does
not prove: that either factor is invertible, or any statement about the
Cayley inverse. -/
theorem transpose_one_sub_smul_skew (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (1 - (dt / 2) • A)ᵀ = 1 + (dt / 2) • A := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA, smul_neg,
    sub_neg_eq_add]

/-- Invertibility of the Cayley denominator: for a real `n × n` matrix `A` with
`Aᵀ = -A` and every real `dt`, `1 - (dt / 2) • A` has nonzero determinant and
hence is invertible. What this proves: the denominator is invertible for every
real `dt`. What it does not prove: orthogonality or the determinant of the
Cayley operator itself. -/
theorem one_sub_smul_skew_det_ne_zero (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (1 - (dt / 2) • A).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ :=
    (Matrix.exists_mulVec_eq_zero_iff (M := 1 - (dt / 2) • A)).mpr hdet
  have hMv : v = (dt / 2) • (A *ᵥ v) := by
    have hsub : (1 - (dt / 2) • A) *ᵥ v = v - (dt / 2) • (A *ᵥ v) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hsub] at hv
    exact sub_eq_zero.mp hv
  have hdot : v ⬝ᵥ v = 0 := by
    calc v ⬝ᵥ v
        = v ⬝ᵥ ((dt / 2) • (A *ᵥ v)) := congrArg (fun w => v ⬝ᵥ w) hMv
      _ = (dt / 2) * (v ⬝ᵥ (A *ᵥ v)) := by rw [dotProduct_smul, smul_eq_mul]
      _ = (dt / 2) * 0 := by rw [skew_dotProduct_mulVec_self n A hA v]
      _ = 0 := by rw [mul_zero]
  exact hv0 (dotProduct_self_eq_zero.mp hdot)

/-- Invertibility of the Cayley numerator: for a real `n × n` matrix `A` with
`Aᵀ = -A` and every real `dt`, `1 + (dt / 2) • A` has nonzero determinant.
What this proves: the numerator is invertible for every real `dt`, by the
transpose relation. What it does not prove: orthogonality or any multi-step
property. -/
theorem one_add_smul_skew_det_ne_zero (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (1 + (dt / 2) • A).det ≠ 0 := by
  have h := one_sub_smul_skew_det_ne_zero n dt A hA
  rw [← transpose_one_sub_smul_skew n dt A hA, Matrix.det_transpose]
  exact h

/-- Cayley orthogonality, left-inverse form: for a real `n × n` matrix `A` with
`Aᵀ = -A` and every real `dt`, `U(dt)ᵀ * U(dt) = 1`. What this proves: the left
orthogonality identity of the single Cayley step. What it does not prove: any
measure-preservation claim or any multi-step composition law. -/
theorem cayley_transpose_mul_self (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (cayleyU n dt A)ᵀ * cayleyU n dt A = 1 := by
  unfold cayleyU
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (dt / 2) • A with hM
  set N : Matrix (Fin n) (Fin n) ℝ := 1 + (dt / 2) • A with hN
  have hMN : Mᵀ = N := by
    rw [hM, hN]
    exact transpose_one_sub_smul_skew n dt A hA
  have hNM : Nᵀ = M := by
    rw [← hMN, Matrix.transpose_transpose]
  have hMinvT : (M⁻¹)ᵀ = N⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hMN]
  have hcomm : M * N = N * M := by
    calc M * N = 1 - ((dt / 2) • A) * ((dt / 2) • A) := by
          rw [hM, hN]
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = N * M := by
          rw [hM, hN]
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
          abel
  have hMdet : M.det ≠ 0 := by
    rw [hM]
    exact one_sub_smul_skew_det_ne_zero n dt A hA
  have hNdet : N.det ≠ 0 := by
    rw [hN]
    exact one_add_smul_skew_det_ne_zero n dt A hA
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.mpr hNdet
  have hinvcomm : N⁻¹ * M⁻¹ = M⁻¹ * N⁻¹ := by
    have hleft : (N⁻¹ * M⁻¹) * (M * N) = 1 := by
      calc (N⁻¹ * M⁻¹) * (M * N)
          = N⁻¹ * (M⁻¹ * M) * N := by noncomm_ring
        _ = N⁻¹ * 1 * N := by rw [Matrix.nonsing_inv_mul M hMu]
        _ = N⁻¹ * N := by simp
        _ = 1 := Matrix.nonsing_inv_mul N hNu
    have hright : (M⁻¹ * N⁻¹) * (N * M) = 1 := by
      calc (M⁻¹ * N⁻¹) * (N * M)
          = M⁻¹ * (N⁻¹ * N) * M := by noncomm_ring
        _ = M⁻¹ * 1 * M := by rw [Matrix.nonsing_inv_mul N hNu]
        _ = M⁻¹ * M := by simp
        _ = 1 := Matrix.nonsing_inv_mul M hMu
    have hEq1 : (M * N)⁻¹ = N⁻¹ * M⁻¹ := Matrix.inv_eq_left_inv hleft
    have hEq2 : (N * M)⁻¹ = M⁻¹ * N⁻¹ := Matrix.inv_eq_left_inv hright
    rw [hcomm] at hEq1
    exact hEq1.symm.trans hEq2
  have hUtrans : (M⁻¹ * N)ᵀ = M * N⁻¹ := by
    rw [Matrix.transpose_mul, hNM, hMinvT]
  rw [hUtrans]
  calc M * N⁻¹ * (M⁻¹ * N)
      = M * (N⁻¹ * M⁻¹) * N := by noncomm_ring
    _ = M * (M⁻¹ * N⁻¹) * N := by rw [hinvcomm]
    _ = (M * M⁻¹) * (N⁻¹ * N) := by noncomm_ring
    _ = 1 := by
        rw [Matrix.mul_nonsing_inv M hMu, Matrix.nonsing_inv_mul N hNu]
        simp

/-- Cayley orthogonality, right-inverse form: for a real `n × n` matrix `A`
with `Aᵀ = -A` and every real `dt`, `U(dt) * U(dt)ᵀ = 1`. What this proves:
the right orthogonality identity of the single Cayley step. What it does not
prove: any multi-step composition law or finite-precision behaviour. -/
theorem cayley_mul_transpose_self (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    cayleyU n dt A * (cayleyU n dt A)ᵀ = 1 := by
  have hleft := cayley_transpose_mul_self n dt A hA
  have hdet : (cayleyU n dt A).det ≠ 0 := by
    intro h0
    have h1 : ((cayleyU n dt A)ᵀ * cayleyU n dt A).det =
        (1 : Matrix (Fin n) (Fin n) ℝ).det := by
      rw [hleft]
    rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hinv : (cayleyU n dt A)⁻¹ = (cayleyU n dt A)ᵀ :=
    Matrix.inv_eq_left_inv hleft
  have hunit : IsUnit (cayleyU n dt A).det := isUnit_iff_ne_zero.mpr hdet
  rw [← hinv]
  exact Matrix.mul_nonsing_inv (cayleyU n dt A) hunit

/-- Cayley inverse equals transpose: for a real `n × n` matrix `A` with
`Aᵀ = -A` and every real `dt`, `U(dt)⁻¹ = U(dt)ᵀ`. What this proves: the
explicit inverse of the single Cayley step. What it does not prove: any
statement about products of several steps or floating-point behaviour. -/
theorem cayley_inv_eq_transpose (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (cayleyU n dt A)⁻¹ = (cayleyU n dt A)ᵀ :=
  Matrix.inv_eq_left_inv (cayley_transpose_mul_self n dt A hA)

/-- Cayley quadratic-form preservation: for a real `n × n` matrix `A` with
`Aᵀ = -A`, every real `dt` and every `v : ℝⁿ`, the Cayley step preserves the
quadratic form `vᵀ v`: `(U v)ᵀ (U v) = vᵀ v`. What this proves: preservation
of the algebraic quadratic form of the single step. What it does not prove:
a product-manifold flow or any finite-precision drift measurement. -/
theorem cayley_dotProduct_preserved (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (v : Fin n → ℝ) :
    (cayleyU n dt A *ᵥ v) ⬝ᵥ (cayleyU n dt A *ᵥ v) = v ⬝ᵥ v := by
  have h1 : (cayleyU n dt A *ᵥ v) ⬝ᵥ (cayleyU n dt A *ᵥ v) =
      ((cayleyU n dt A)ᵀ *ᵥ (cayleyU n dt A *ᵥ v)) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1, Matrix.mulVec_mulVec, cayley_transpose_mul_self n dt A hA, Matrix.one_mulVec]

/-- Determinant of the Cayley operator: for a real `n × n` matrix `A` with
`Aᵀ = -A` and every real `dt`, `(cayleyU n dt A).det = 1`. What this proves:
the single Cayley step lies in `SO(n)` at the determinant level, since the
numerator is the transpose of the denominator. What it does not prove: any
statement about powers, products of steps with different `dt`, or the complex
unitary analogue. -/
theorem cayley_det_eq_one (n : ℕ) (dt : ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) : (cayleyU n dt A).det = 1 := by
  unfold cayleyU
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (dt / 2) • A with hM
  set N : Matrix (Fin n) (Fin n) ℝ := 1 + (dt / 2) • A with hN
  have hMN : Mᵀ = N := by
    rw [hM, hN]
    exact transpose_one_sub_smul_skew n dt A hA
  have hMdet : M.det ≠ 0 := by
    rw [hM]
    exact one_sub_smul_skew_det_ne_zero n dt A hA
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  calc (M⁻¹ * N).det = M⁻¹.det * N.det := Matrix.det_mul M⁻¹ N
    _ = M⁻¹.det * M.det := by rw [← hMN, Matrix.det_transpose]
    _ = 1 := Matrix.det_nonsing_inv_mul_det M hMu

/-! ## 2. `SO(n)` predicate and `k`-step closure -/

/-- The special orthogonal predicate used in this module: a real `n × n`
matrix `U` is special orthogonal when `Uᵀ * U = 1`, `U * Uᵀ = 1` and
`U.det = 1`. This is a definition, not a theorem. It is stated explicitly
rather than through a Mathlib structure so that closure under multiplication
and powers is transparent; it does not assert any Lie-group manifold
structure. -/
def IsSpecialOrthogonal {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ U.det = 1

/-- The single Cayley step is special orthogonal: if `Aᵀ = -A`, then
`IsSpecialOrthogonal (cayleyU n dt A)`. What this proves: both orthogonality
identities and determinant `1` for one step. What it does not prove: closure
under composition (proved separately below) or that the map `dt ↦ cayleyU n dt A`
is a group homomorphism (it is not). -/
theorem cayley_isSpecialOrthogonal (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    IsSpecialOrthogonal (cayleyU n dt A) :=
  ⟨cayley_transpose_mul_self n dt A hA,
    cayley_mul_transpose_self n dt A hA,
    cayley_det_eq_one n dt A hA⟩

/-- The identity matrix is special orthogonal. What this proves: the base case
`k = 0` for power closure. What it does not prove: any statement about nonempty
products. -/
theorem isSpecialOrthogonal_one {n : ℕ} :
    IsSpecialOrthogonal (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · exact Matrix.det_one

/-- The product of two special orthogonal matrices is special orthogonal. What
this proves: closure of the `IsSpecialOrthogonal` predicate under matrix
multiplication. What it does not prove: commutativity, or that the product
comes from a single Cayley step. -/
theorem isSpecialOrthogonal_mul {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsSpecialOrthogonal U) (hV : IsSpecialOrthogonal V) :
    IsSpecialOrthogonal (U * V) := by
  refine ⟨?_, ?_, ?_⟩
  · calc (U * V)ᵀ * (U * V)
        = Vᵀ * (Uᵀ * U) * V := by
            rw [Matrix.transpose_mul]
            noncomm_ring
      _ = Vᵀ * 1 * V := by rw [hU.1]
      _ = Vᵀ * V := by rw [Matrix.mul_one]
      _ = 1 := hV.1
  · calc (U * V) * (U * V)ᵀ
        = U * (V * Vᵀ) * Uᵀ := by
            rw [Matrix.transpose_mul]
            noncomm_ring
      _ = U * 1 * Uᵀ := by rw [hV.2.1]
      _ = U * Uᵀ := by rw [Matrix.mul_one]
      _ = 1 := hU.2.1
  · rw [Matrix.det_mul, hU.2.2, hV.2.2, mul_one]

/-- `k`-step closure in `SO(n)`: for a real `n × n` matrix `A` with `Aᵀ = -A`,
every real `dt` and every `k : ℕ`, the `k`-fold product
`(cayleyU n dt A) ^ k` is special orthogonal. What this proves: every natural
power of a single Cayley step is orthogonal with determinant `1`, by
induction on `k`. What it does not prove: that `(cayleyU n dt A) ^ k` equals
`cayleyU n (k * dt) A` (that semigroup law is false), nor any convergence or
stability estimate. -/
theorem cayley_pow_isSpecialOrthogonal (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (k : ℕ) :
    IsSpecialOrthogonal ((cayleyU n dt A) ^ k) := by
  induction k with
  | zero => simpa using (isSpecialOrthogonal_one (n := n))
  | succ k ih =>
      rw [pow_succ]
      exact isSpecialOrthogonal_mul ih (cayley_isSpecialOrthogonal n dt A hA)

/-- `k`-step left orthogonality: `((cayleyU n dt A) ^ k)ᵀ * (cayleyU n dt A) ^ k = 1`.
What this proves: the left orthogonality half of `k`-step closure. What it
does not prove: any statement about different step sizes or about the
exponential of `dt • A`. -/
theorem cayley_pow_transpose_mul_self (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (k : ℕ) :
    ((cayleyU n dt A) ^ k)ᵀ * (cayleyU n dt A) ^ k = 1 :=
  (cayley_pow_isSpecialOrthogonal n dt A hA k).1

/-- `k`-step right orthogonality: `(cayleyU n dt A) ^ k * ((cayleyU n dt A) ^ k)ᵀ = 1`.
What this proves: the right orthogonality half of `k`-step closure. What it
does not prove: any statement about different step sizes or about the
exponential of `dt • A`. -/
theorem cayley_pow_mul_transpose_self (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (k : ℕ) :
    (cayleyU n dt A) ^ k * ((cayleyU n dt A) ^ k)ᵀ = 1 :=
  (cayley_pow_isSpecialOrthogonal n dt A hA k).2.1

/-- `k`-step determinant: `((cayleyU n dt A) ^ k).det = 1`. What this proves:
the determinant condition for every natural power of a single Cayley step.
What it does not prove: any statement about products of Cayley steps with
different step sizes. -/
theorem cayley_pow_det_eq_one (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (k : ℕ) :
    ((cayleyU n dt A) ^ k).det = 1 :=
  (cayley_pow_isSpecialOrthogonal n dt A hA k).2.2

/-! ## 3. Time symmetry -/

/-- Time symmetry: for a real `n × n` matrix `A` with `Aᵀ = -A` and every real
`dt`, `cayleyU n (-dt) A = (cayleyU n dt A)ᵀ`. What this proves: reversing the
step direction equals transposing the step matrix. What it does not prove: a
semigroup law `U(t₁) U(t₂) = U(t₁ + t₂)` or that the Cayley map is the
exponential. -/
theorem cayleyU_neg_eq_transpose (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    cayleyU n (-dt) A = (cayleyU n dt A)ᵀ := by
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (dt / 2) • A with hM
  set N : Matrix (Fin n) (Fin n) ℝ := 1 + (dt / 2) • A with hN
  have hMN : Mᵀ = N := by
    rw [hM, hN]
    exact transpose_one_sub_smul_skew n dt A hA
  have hNM : Nᵀ = M := by
    rw [← hMN, Matrix.transpose_transpose]
  have hMdet : M.det ≠ 0 := by
    rw [hM]
    exact one_sub_smul_skew_det_ne_zero n dt A hA
  have hNdet : N.det ≠ 0 := by
    rw [hN]
    exact one_add_smul_skew_det_ne_zero n dt A hA
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hNu : IsUnit N.det := isUnit_iff_ne_zero.mpr hNdet
  have hcomm : M * N = N * M := by
    calc M * N = 1 - ((dt / 2) • A) * ((dt / 2) • A) := by
          rw [hM, hN]
          simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
          abel
      _ = N * M := by
          rw [hM, hN]
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
          abel
  have hinvcomm : N⁻¹ * M = M * N⁻¹ := by
    calc N⁻¹ * M
        = N⁻¹ * M * 1 := by rw [Matrix.mul_one]
      _ = N⁻¹ * M * (N * N⁻¹) := by rw [Matrix.mul_nonsing_inv N hNu]
      _ = N⁻¹ * (M * N) * N⁻¹ := by noncomm_ring
      _ = N⁻¹ * (N * M) * N⁻¹ := by rw [hcomm]
      _ = (N⁻¹ * N) * M * N⁻¹ := by noncomm_ring
      _ = 1 * M * N⁻¹ := by rw [Matrix.nonsing_inv_mul N hNu]
      _ = M * N⁻¹ := by rw [Matrix.one_mul]
  have hUneg : cayleyU n (-dt) A = N⁻¹ * M := by
    unfold cayleyU
    rw [show -dt / 2 = -(dt / 2) by ring]
    simp only [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    rw [← hN, ← hM]
  have hUtrans : (cayleyU n dt A)ᵀ = M * N⁻¹ := by
    unfold cayleyU
    rw [← hM, ← hN, Matrix.transpose_mul, hNM]
    rw [Matrix.transpose_nonsing_inv, hMN]
  rw [hUneg, hUtrans, hinvcomm]

/-! ## 4. Euclidean norm and Cayley denominator non-expansiveness -/

/-- The standard Euclidean (ℓ²) norm on `Fin n → ℝ`, transferred from
`EuclideanSpace ℝ (Fin n)` via `WithLp.toLp 2`. This is a definition, not a
theorem. The ambient Pi norm on `Fin n → ℝ` is the sup norm, so the Euclidean
norm is named explicitly; it is not the sup norm and does not itself assert
any inner-product or completeness property. -/
def euclidNorm {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n))‖

/-- Nonnegativity of `euclidNorm`. What this proves: `0 ≤ euclidNorm v` for
every vector. What it does not prove: any strict positivity or equivalence
with the sup norm. -/
theorem euclidNorm_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ euclidNorm v :=
  norm_nonneg _

/-- Squared Euclidean norm equals the dot product: `euclidNorm v ^ 2 = v ⬝ᵥ v`.
What this proves: the algebraic identity linking `euclidNorm` to the standard
real dot product on `Fin n → ℝ`. What it does not prove: anything about
finite-precision computation of the norm. -/
theorem euclidNorm_sq {n : ℕ} (v : Fin n → ℝ) :
    euclidNorm v ^ 2 = v ⬝ᵥ v := by
  unfold euclidNorm
  rw [← real_inner_self_eq_norm_sq]
  rw [EuclideanSpace.inner_toLp_toLp]
  simp

/-- Square-root form of `euclidNorm`: `euclidNorm v = √(v ⬝ᵥ v)`. What this
proves: the Euclidean norm as the square root of the dot product. What it
does not prove: any numerical bound on the square root or rounding error. -/
theorem euclidNorm_eq_sqrt {n : ℕ} (v : Fin n → ℝ) :
    euclidNorm v = Real.sqrt (v ⬝ᵥ v) := by
  rw [← euclidNorm_sq v, Real.sqrt_sq (euclidNorm_nonneg v)]

/-- Triangle inequality for `euclidNorm`: `euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y`.
What this proves: the subadditivity of the transferred Euclidean norm.What it
does not prove: any bound with respect to the sup norm or any operator norm
on matrices. -/
theorem euclidNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    euclidNorm (x + y) ≤ euclidNorm x + euclidNorm y := by
  unfold euclidNorm
  have h := norm_add_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))
  simpa only [WithLp.toLp_add] using h

/-- Subadditivity for a difference: `euclidNorm (x - y) ≤ euclidNorm x + euclidNorm y`.
What this proves: the sum-of-norms bound for a vector difference. What it
does not prove: the reverse triangle inequality by itself, nor any statement
about the sup norm. -/
theorem euclidNorm_sub_le {n : ℕ} (x y : Fin n → ℝ) :
    euclidNorm (x - y) ≤ euclidNorm x + euclidNorm y := by
  unfold euclidNorm
  have h := norm_sub_le (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))
    (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))
  simpa only [WithLp.toLp_sub] using h

/-- Expansion of a perturbed dot product: for real `c` and vectors `v, w`,
`(v - c • w) ⬝ᵥ (v - c • w) = v ⬝ᵥ v - 2 * c * (v ⬝ᵥ w) + c ^ 2 * (w ⬝ᵥ w)`.
What this proves: the algebraic bilinear expansion used for the Cayley
denominator norm identity. What it does not prove: any inequality or any
statement about skew matrices. -/
theorem dotProduct_sub_smul_self {n : ℕ} (c : ℝ) (v w : Fin n → ℝ) :
    (v - c • w) ⬝ᵥ (v - c • w) =
      v ⬝ᵥ v - 2 * c * (v ⬝ᵥ w) + c ^ 2 * (w ⬝ᵥ w) := by
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  have hcomm : w ⬝ᵥ v = v ⬝ᵥ w := dotProduct_comm w v
  rw [hcomm]
  ring

/-- Squared norm expansion of the Cayley denominator: for a real `n × n` matrix
`A` with `Aᵀ = -A`, every real `dt` and every `v : ℝⁿ`,
`euclidNorm ((1 - (dt / 2) • A) *ᵥ v) ^ 2
  = euclidNorm v ^ 2 + (dt ^ 2 / 4) * euclidNorm (A *ᵥ v) ^ 2`.
What this proves: the exact two-term identity following from
`v ⬝ᵥ (A *ᵥ v) = 0`. What it does not prove: any statement about the
matrix exponential, or any time-dependent inhomogeneous term. -/
theorem cayley_denominator_norm_sq (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (v : Fin n → ℝ) :
    euclidNorm ((1 - (dt / 2) • A) *ᵥ v) ^ 2 =
      euclidNorm v ^ 2 + (dt ^ 2 / 4) * euclidNorm (A *ᵥ v) ^ 2 := by
  set w : Fin n → ℝ := A *ᵥ v with hw
  have hv : (1 - (dt / 2) • A) *ᵥ v = v - (dt / 2) • w := by
    rw [hw, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  have hzero : v ⬝ᵥ w = 0 := by
    rw [hw]
    exact skew_dotProduct_mulVec_self n A hA v
  simp only [euclidNorm_sq]
  rw [hv, dotProduct_sub_smul_self, hzero]
  simp only [mul_zero, sub_zero]
  ring

/-- Non-expansiveness of the Cayley denominator: for a real `n × n` matrix `A`
with `Aᵀ = -A`, every real `dt` and every `v : ℝⁿ`,
`euclidNorm v ≤ euclidNorm ((1 - (dt / 2) • A) *ᵥ v)`. What this proves: the
denominator never shortens a vector in the Euclidean norm, because the
squared norm gains the nonnegative term `(dt ^ 2 / 4) * ‖A v‖²`. What it does
not prove: any bound in the sup norm or any finite-precision stability claim. -/
theorem cayley_denominator_nonexpansive (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (v : Fin n → ℝ) :
    euclidNorm v ≤ euclidNorm ((1 - (dt / 2) • A) *ᵥ v) := by
  have hexp := cayley_denominator_norm_sq n dt A hA v
  have hdt : 0 ≤ dt ^ 2 / 4 := div_nonneg (sq_nonneg dt) (by norm_num)
  have hAv : 0 ≤ euclidNorm (A *ᵥ v) ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ (dt ^ 2 / 4) * euclidNorm (A *ᵥ v) ^ 2 :=
    mul_nonneg hdt hAv
  have hdot : v ⬝ᵥ v ≤
      ((1 - (dt / 2) • A) *ᵥ v) ⬝ᵥ ((1 - (dt / 2) • A) *ᵥ v) := by
    rw [← euclidNorm_sq v, ← euclidNorm_sq ((1 - (dt / 2) • A) *ᵥ v)]
    linarith
  rw [euclidNorm_eq_sqrt, euclidNorm_eq_sqrt]
  exact Real.sqrt_le_sqrt hdot

/-- The Cayley step preserves `euclidNorm`: for a real `n × n` matrix `A` with
`Aᵀ = -A`, every real `dt` and every `v : ℝⁿ`,
`euclidNorm (cayleyU n dt A *ᵥ v) = euclidNorm v`. What this proves: exact
Euclidean-norm conservation for one exact Cayley step. What it does not prove:
any finite-precision drift estimate; exact conservation is a theorem, not a
measurement of floating-point arithmetic. -/
theorem euclidNorm_cayleyU_mulVec (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (v : Fin n → ℝ) :
    euclidNorm (cayleyU n dt A *ᵥ v) = euclidNorm v := by
  rw [euclidNorm_eq_sqrt, euclidNorm_eq_sqrt]
  rw [cayley_dotProduct_preserved n dt A hA v]

/-- Non-expansiveness of the inverse Cayley denominator: for a real `n × n`
matrix `A` with `Aᵀ = -A`, every real `dt` and every `r : ℝⁿ`,
`euclidNorm ((1 - (dt / 2) • A)⁻¹ *ᵥ r) ≤ euclidNorm r`. What this proves:
the inverse of the Cayley denominator never lengthens a forcing vector. What
it does not prove: any statement about the sup norm, or any finite-precision
rounding bound. -/
theorem cayley_inv_mulVec_norm_le (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (r : Fin n → ℝ) :
    euclidNorm ((1 - (dt / 2) • A)⁻¹ *ᵥ r) ≤ euclidNorm r := by
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (dt / 2) • A with hM
  have hMdet : M.det ≠ 0 := by
    rw [hM]
    exact one_sub_smul_skew_det_ne_zero n dt A hA
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have h := cayley_denominator_nonexpansive n dt A hA (M⁻¹ *ᵥ r)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMu, Matrix.one_mulVec] at h
  exact h

/-! ## 5. Backward-error bound for an inexact step -/

/-- One-step backward-error bound: if a real `n × n` matrix `A` satisfies
`Aᵀ = -A` and vectors `zNext, zPrev, r : ℝⁿ` satisfy the inexact step equation
`(1 - (dt / 2) • A) *ᵥ zNext = (1 + (dt / 2) • A) *ᵥ zPrev + r`, then
`|euclidNorm zNext - euclidNorm zPrev| ≤ euclidNorm r`. What this proves: the
perturbation `r` bounds the change in Euclidean norm over one inexact step,
because the exact step preserves norm and the inverse denominator is
non-expansive. What it does not prove: any assertion about IEEE 754 rounding,
underflow, overflow, or a particular floating-point implementation. -/
theorem cayley_backward_error_step (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A)
    (zNext zPrev r : Fin n → ℝ)
    (hstep : (1 - (dt / 2) • A) *ᵥ zNext =
      (1 + (dt / 2) • A) *ᵥ zPrev + r) :
    |euclidNorm zNext - euclidNorm zPrev| ≤ euclidNorm r := by
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (dt / 2) • A with hM
  set N : Matrix (Fin n) (Fin n) ℝ := 1 + (dt / 2) • A with hN
  have hMdet : M.det ≠ 0 := by
    rw [hM]
    exact one_sub_smul_skew_det_ne_zero n dt A hA
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hstepM : M *ᵥ zNext = N *ᵥ zPrev + r := by
    rw [hM, hN]
    exact hstep
  have hz : zNext = cayleyU n dt A *ᵥ zPrev + M⁻¹ *ᵥ r := by
    have hleft := congrArg (fun w : Fin n → ℝ => M⁻¹ *ᵥ w) hstepM
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMu, Matrix.one_mulVec] at hleft
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec] at hleft
    have hMNdef : cayleyU n dt A = M⁻¹ * N := by
      unfold cayleyU
      rw [← hM, ← hN]
    rw [hMNdef]
    exact hleft
  have hnormU : euclidNorm (cayleyU n dt A *ᵥ zPrev) = euclidNorm zPrev :=
    euclidNorm_cayleyU_mulVec n dt A hA zPrev
  have hw : euclidNorm (M⁻¹ *ᵥ r) ≤ euclidNorm r := by
    simpa only [hM] using cayley_inv_mulVec_norm_le n dt A hA r
  have h1 : euclidNorm zNext ≤ euclidNorm zPrev + euclidNorm r := by
    calc euclidNorm zNext
        = euclidNorm (cayleyU n dt A *ᵥ zPrev + M⁻¹ *ᵥ r) := by rw [hz]
      _ ≤ euclidNorm (cayleyU n dt A *ᵥ zPrev) + euclidNorm (M⁻¹ *ᵥ r) :=
          euclidNorm_add_le _ _
      _ = euclidNorm zPrev + euclidNorm (M⁻¹ *ᵥ r) := by rw [hnormU]
      _ ≤ euclidNorm zPrev + euclidNorm r := by linarith [hw]
  have hsub : zNext - M⁻¹ *ᵥ r = cayleyU n dt A *ᵥ zPrev := by
    rw [hz, add_sub_cancel_right]
  have h2 : euclidNorm zPrev ≤ euclidNorm zNext + euclidNorm r := by
    have htri : euclidNorm (cayleyU n dt A *ᵥ zPrev) ≤
        euclidNorm zNext + euclidNorm (M⁻¹ *ᵥ r) := by
      rw [← hsub]
      exact euclidNorm_sub_le zNext (M⁻¹ *ᵥ r)
    calc euclidNorm zPrev
        = euclidNorm (cayleyU n dt A *ᵥ zPrev) := hnormU.symm
      _ ≤ euclidNorm zNext + euclidNorm (M⁻¹ *ᵥ r) := htri
      _ ≤ euclidNorm zNext + euclidNorm r := by linarith [hw]
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- `k`-step backward-error bound: for a real `n × n` matrix `A` with
`Aᵀ = -A`, sequences `z r : ℕ → ℝⁿ`, and every `k : ℕ`, if for all `j < k`
`(1 - (dt / 2) • A) *ᵥ z (j + 1) = (1 + (dt / 2) • A) *ᵥ z j + r j`, then
`|euclidNorm (z k) - euclidNorm (z 0)| ≤ ∑ j ∈ Finset.range k, euclidNorm (r j)`.
What this proves: the accumulated norm drift over `k` inexact steps is bounded
by the sum of the individual residual norms, by induction on `k`. What it does
not prove: any model of IEEE 754 arithmetic, rounding errors of a particular
implementation, or a sharpness statement; it bounds accumulation but does not
model floating-point arithmetic. -/
theorem cayley_backward_error_kstep (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A)
    (z r : ℕ → Fin n → ℝ) (k : ℕ)
    (hstep : ∀ j < k, (1 - (dt / 2) • A) *ᵥ z (j + 1) =
      (1 + (dt / 2) • A) *ᵥ z j + r j) :
    |euclidNorm (z k) - euclidNorm (z 0)| ≤
      ∑ j ∈ Finset.range k, euclidNorm (r j) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep' : ∀ j < k, (1 - (dt / 2) • A) *ᵥ z (j + 1) =
          (1 + (dt / 2) • A) *ᵥ z j + r j :=
        fun j hj => hstep j (Nat.lt_succ_of_lt hj)
      have ih' := ih hstep'
      have hlast : |euclidNorm (z (k + 1)) - euclidNorm (z k)| ≤ euclidNorm (r k) :=
        cayley_backward_error_step n dt A hA (z (k + 1)) (z k) (r k)
          (hstep k (Nat.lt_succ_self k))
      have htri : |euclidNorm (z (k + 1)) - euclidNorm (z 0)| ≤
          |euclidNorm (z (k + 1)) - euclidNorm (z k)| +
            |euclidNorm (z k) - euclidNorm (z 0)| := by
        have hadd := abs_add_le (euclidNorm (z (k + 1)) - euclidNorm (z k))
          (euclidNorm (z k) - euclidNorm (z 0))
        have heq : (euclidNorm (z (k + 1)) - euclidNorm (z k)) +
            (euclidNorm (z k) - euclidNorm (z 0)) =
            euclidNorm (z (k + 1)) - euclidNorm (z 0) := by ring
        rwa [heq] at hadd
      rw [Finset.sum_range_succ]
      calc |euclidNorm (z (k + 1)) - euclidNorm (z 0)|
          ≤ |euclidNorm (z (k + 1)) - euclidNorm (z k)| +
              |euclidNorm (z k) - euclidNorm (z 0)| := htri
        _ ≤ euclidNorm (r k) + ∑ j ∈ Finset.range k, euclidNorm (r j) :=
            add_le_add hlast ih'
        _ = (∑ j ∈ Finset.range k, euclidNorm (r j)) + euclidNorm (r k) := by
            rw [add_comm]

/-! ## 6. Algebraic second-order remainder -/

/-- The Cayley step at zero step size: `cayleyU n 0 A = 1` for every real
`n × n` matrix `A`. What this proves: the identity value at `dt = 0`. What it
does not prove: any differentiability or exponential comparison. This theorem
does not require skew-symmetry of `A`. -/
theorem cayleyU_zero (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    cayleyU n 0 A = 1 := by
  unfold cayleyU
  simp

/-- Exact algebraic second-order remainder of the Cayley step: for a real
`n × n` matrix `A` with `Aᵀ = -A` and every real `dt`,
`cayleyU n dt A = 1 + dt • A + (dt ^ 2 / 2) • ((1 - (dt / 2) • A)⁻¹ * (A * A))`.
What this proves: the exact matrix identity whose first two terms agree with
the Taylor expansion `1 + dt • A + (dt ^ 2 / 2) • A ^ 2` of `exp(dt • A)` and
whose `dt²` coefficient is the invertible-denominator correction
`(1 - (dt / 2) • A)⁻¹ * (A * A)`. What it does not prove: an asymptotic
`O(dt ^ 3)` bound against `NormedSpace.exp (dt • A)`, any analytic limit as
`dt → 0`, or any error estimate in a matrix norm. -/
theorem cayleyU_second_order_remainder (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    cayleyU n dt A = 1 + dt • A +
      (dt ^ 2 / 2) • ((1 - (dt / 2) • A)⁻¹ * (A * A)) := by
  set M : Matrix (Fin n) (Fin n) ℝ := 1 - (dt / 2) • A with hM
  set N : Matrix (Fin n) (Fin n) ℝ := 1 + (dt / 2) • A with hN
  have hMdet : M.det ≠ 0 := by
    rw [hM]
    exact one_sub_smul_skew_det_ne_zero n dt A hA
  have hMu : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
  have hU : cayleyU n dt A = M⁻¹ * N := by
    unfold cayleyU
    rw [← hM, ← hN]
  have hMulU : M * cayleyU n dt A = N := by
    rw [hU, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hMu, Matrix.one_mul]
  set RHS : Matrix (Fin n) (Fin n) ℝ :=
    1 + dt • A + (dt ^ 2 / 2) • (M⁻¹ * (A * A)) with hRHS
  have hMulR : M * RHS = N := by
    rw [hRHS, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv M hMu,
      Matrix.one_mul, hM, hN]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_sub, smul_smul]
    rw [show dt * (dt / 2) = dt ^ 2 / 2 by ring]
    module
  have hkey : M⁻¹ * (M * cayleyU n dt A) = M⁻¹ * (M * RHS) := by
    rw [hMulU, hMulR]
  simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hMu, Matrix.one_mul]
    using hkey

end RiemannWorldCayleyIter
