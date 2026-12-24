import Mathlib

/-!
# Riemann-World — Log-Cholesky, inverse Cholesky on `Fin 3`, and covariance pushforward

Author of record: Kin Cheong Yim, Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This module is self-contained (it imports only Mathlib) and contains three
Independent blocks over the real numbers:

1. The forward log-Cholesky map at arbitrary finite dimension `n`, its
   lower-triangular structure, determinant, positivity, and Gram positive
   definiteness.
2. An explicit inverse Cholesky construction on `Fin 3` for positive-definite
   matrices, uniqueness of the positive-diagonal lower-triangular factor, and
   a parameterization by six real coordinates.
3. Functoriality of the covariance pushforward through Jacobian matrices of
   differentiable maps between finite-dimensional real inner-product spaces,
   together with preservation of positive definiteness under congruence.

Every theorem below has a doc comment stating what it proves and what it does
not prove. No result here is a numerical measurement, and no geometric
manifold, chart, or field claim is formalised.
-/

noncomputable section

open Matrix

namespace RiemannWorldCholesky

/-! ## Part 1 — Forward log-Cholesky map at arbitrary finite dimension -/

/-- The forward log-Cholesky matrix at finite dimension `n`: diagonal entries
are `Real.exp (d i)` and strict lower-triangular entries are `off i j`; all
strict upper-triangular entries are `0`. This is a definition, not a theorem.
-/
def logCholeskyL {n : ℕ} (d : Fin n → ℝ) (off : Fin n → Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then Real.exp (d i) else if j < i then off i j else 0

/-- The diagonal entry of `logCholeskyL` is `Real.exp (d i)`. This tactic
lemma only unfolds the definition at the diagonal; it makes no claim about
positive definiteness by itself. -/
@[simp]
theorem logCholeskyL_diag {n : ℕ} (d : Fin n → ℝ) (off : Fin n → Fin n → ℝ)
    (i : Fin n) : logCholeskyL d off i i = Real.exp (d i) := by
  simp [logCholeskyL]

/-- Strict upper-triangular entries of `logCholeskyL` vanish: for `i < j`,
`logCholeskyL d off i j = 0`. This proves the vanishing entry property only;
the lower-triangular packaging is the next theorem. -/
theorem logCholeskyL_apply_of_lt {n : ℕ} (d : Fin n → ℝ)
    (off : Fin n → Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    logCholeskyL d off i j = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  have hnot : ¬ j < i := not_lt.mpr hij.le
  simp [logCholeskyL, hne, hnot]

/-- `logCholeskyL` is lower triangular in Mathlib's `BlockTriangular`
convention: `(logCholeskyL d off).BlockTriangular OrderDual.toDual`, which is
definitionally `Matrix.IsLowerTriangular`. This proves the triangular shape
only; determinant positivity and Gram positive definiteness are separate
theorems below. -/
theorem logCholeskyL_blockTriangular {n : ℕ} (d : Fin n → ℝ)
    (off : Fin n → Fin n → ℝ) :
    (logCholeskyL d off).BlockTriangular OrderDual.toDual := by
  intro i j hij
  exact logCholeskyL_apply_of_lt d off hij

/-- `logCholeskyL` is lower triangular in Mathlib's `Matrix.IsLowerTriangular`
form (`BlockTriangular` with the dual order). This is a thin restatement of
`logCholeskyL_blockTriangular`; it adds no geometric claim. -/
theorem logCholeskyL_isLowerTriangular {n : ℕ} (d : Fin n → ℝ)
    (off : Fin n → Fin n → ℝ) :
    (logCholeskyL d off).IsLowerTriangular :=
  logCholeskyL_blockTriangular d off

/-- Determinant of `logCholeskyL` is the product of its diagonal entries,
`∏ i, Real.exp (d i)`. This uses lower triangularity and the triangular
determinant formula; it does not by itself claim the determinant is nonzero or
that the Gram form is positive definite. -/
theorem logCholeskyL_det {n : ℕ} (d : Fin n → ℝ) (off : Fin n → Fin n → ℝ) :
    (logCholeskyL d off).det = ∏ i, Real.exp (d i) := by
  rw [Matrix.det_of_isLowerTriangular _ (logCholeskyL_isLowerTriangular d off)]
  exact Finset.prod_congr rfl fun i _ => logCholeskyL_diag d off i

/-- The determinant of `logCholeskyL` is strictly positive. This proves
positivity only; it does not prove any other positivity property of the
matrix entries. -/
theorem logCholeskyL_det_pos {n : ℕ} (d : Fin n → ℝ) (off : Fin n → Fin n → ℝ) :
    0 < (logCholeskyL d off).det := by
  rw [logCholeskyL_det]
  exact Finset.prod_pos fun i _ => Real.exp_pos (d i)

/-- Supporting Gram identity: for every real `n × n` matrix `L` and vector
`x`, `xᵀ (L Lᵀ) x = (Lᵀ x)ᵀ (Lᵀ x)`. This is an algebraic identity only;
strict positivity needs injectivity of `Lᵀ` on nonzero vectors. -/
theorem gram_dotProduct {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Supporting injectivity fact: if `L` has nonzero determinant and `x ≠ 0`,
then `Lᵀ *ᵥ x ≠ 0`. This proves vector nonvanishing only; it is used to obtain
strict positivity of the Gram quadratic form. -/
theorem transpose_mulVec_ne_zero {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.det ≠ 0) {x : Fin n → ℝ} (hx : x ≠ 0) : Lᵀ *ᵥ x ≠ 0 := by
  intro h
  have hdet : Lᵀ.det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Lᵀ)).mp ⟨x, hx, h⟩
  rw [Matrix.det_transpose] at hdet
  exact hL hdet

/-- Positive definiteness of a full-rank real Gram form: for any real `n × n`
matrix `L` with nonzero determinant, `L * Lᵀ` is `Matrix.PosDef` in arbitrary
finite dimension `n`. This proves the Gram positive-definiteness statement
only; it does not construct a Cholesky factor or identify a covariance field.
-/
theorem gram_posDef {n : ℕ} (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0) :
    (L * Lᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simpa using Matrix.isHermitian_mul_conjTranspose_self L
  · intro x hx
    have hstar : star x = x := by
      funext i
      simp
    rw [hstar, gram_dotProduct]
    have hne : Lᵀ *ᵥ x ≠ 0 := transpose_mulVec_ne_zero L hL hx
    have hnonneg : 0 ≤ (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((Lᵀ *ᵥ x) i)
    have hne0 : (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) ≠ 0 :=
      fun h => hne (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

/-- The Gram form `L * Lᵀ` of the forward log-Cholesky matrix is positive
definite in arbitrary finite dimension `n`. This follows from its strictly
positive determinant. It proves positive definiteness of this Gram form only;
it does not prove that every positive-definite matrix arises this way.
-/
theorem logCholeskyL_gram_posDef {n : ℕ} (d : Fin n → ℝ)
    (off : Fin n → Fin n → ℝ) :
    (logCholeskyL d off * (logCholeskyL d off)ᵀ).PosDef := by
  have hdet : (logCholeskyL d off).det ≠ 0 :=
    ne_of_gt (logCholeskyL_det_pos d off)
  exact gram_posDef (logCholeskyL d off) hdet

/-! ## Part 2 — Inverse Cholesky on `Fin 3` and uniqueness -/

/-- First diagonal entry of the explicit `Fin 3` Cholesky construction:
`Real.sqrt (S 0 0)`. This is a definition, not a theorem; it is meaningful as
a Cholesky factor only under `S.PosDef`, proved below. -/
def chol3l00 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (S 0 0)

/-- Second-row first-column entry `S 1 0 / sqrt(S 0 0)` of the explicit
Cholesky construction. Definition only. -/
def chol3l10 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  S 1 0 / chol3l00 S

/-- Third-row first-column entry `S 2 0 / sqrt(S 0 0)` of the explicit
Cholesky construction. Definition only. -/
def chol3l20 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  S 2 0 / chol3l00 S

/-- Second diagonal entry `sqrt(S 1 1 - (l10)^2)` of the explicit `Fin 3`
Cholesky construction. Definition only. -/
def chol3l11 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (S 1 1 - chol3l10 S ^ 2)

/-- Third-row second-column entry `(S 2 1 - l20 * l10) / l11` of the explicit
`Fin 3` Cholesky construction. Definition only. -/
def chol3l21 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (S 2 1 - chol3l20 S * chol3l10 S) / chol3l11 S

/-- Third diagonal entry `sqrt(S 2 2 - l20^2 - l21^2)` of the explicit `Fin 3`
Cholesky construction. Definition only. -/
def chol3l22 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (S 2 2 - chol3l20 S ^ 2 - chol3l21 S ^ 2)

/-- The explicit `Fin 3` lower-triangular Cholesky matrix built from `S`.
Definition only; its lower-triangularity, positive diagonal and Gram identity
`chol3 S * (chol3 S)ᵀ = S` are proved below under `S.PosDef`. -/
def chol3 (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![chol3l00 S, 0, 0;
     chol3l10 S, chol3l11 S, 0;
     chol3l20 S, chol3l21 S, chol3l22 S]

/-- A positive-definite real `3 × 3` matrix is symmetric entrywise. This
follows from the Hermitian condition in `Matrix.PosDef`; it adds no
positive-definiteness conclusion by itself. -/
theorem posDef_entry_symm {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef)
    (i j : Fin 3) : S i j = S j i := by
  have h := hS.isHermitian.eq
  have hij := congr_fun (congr_fun h i) j
  simpa [Matrix.conjTranspose_apply] using hij.symm

/-- Explicit quadratic-form expansion for a real `3 × 3` matrix `S` and vector
`![x0, x1, x2]`. This is an algebraic identity only; positivity requires
`S.PosDef` and a nonzero vector. -/
theorem quad3 {S : Matrix (Fin 3) (Fin 3) ℝ} (x0 x1 x2 : ℝ) :
    (![x0, x1, x2] : Fin 3 → ℝ) ⬝ᵥ (S *ᵥ ![x0, x1, x2]) =
      x0 * (S 0 0 * x0 + S 0 1 * x1 + S 0 2 * x2) +
      x1 * (S 1 0 * x0 + S 1 1 * x1 + S 1 2 * x2) +
      x2 * (S 2 0 * x0 + S 2 1 * x1 + S 2 2 * x2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- For a positive-definite real `3 × 3` matrix `S` and any nonzero vector
`x`, the quadratic form `xᵀ S x` is strictly positive. This restates the
dot-product definition of `Matrix.PosDef` over `ℝ`; it does not prove any
specific matrix is positive definite. -/
theorem posDef_quad_pos {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosDef)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (S *ᵥ x) := by
  simpa using hS.dotProduct_mulVec_pos hx

/-- The first diagonal entry `sqrt(S 0 0)` of the explicit `Fin 3` Cholesky
construction is strictly positive when `S.PosDef`. This proves positivity of
one constructed scalar only; it does not prove the full Gram identity. -/
theorem chol3l00_pos (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    0 < chol3l00 S := by
  unfold chol3l00
  exact Real.sqrt_pos.mpr (hS.diag_pos (i := 0))

/-- The square of the first Cholesky diagonal entry equals `S 0 0` when
`S.PosDef`. This is an algebraic identity for the constructed scalar only. -/
theorem chol3l00_sq (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l00 S ^ 2 = S 0 0 := by
  unfold chol3l00
  exact Real.sq_sqrt (le_of_lt (hS.diag_pos (i := 0)))

/-- The radicand `S 1 1 - (chol3l10 S)^2` of the second Cholesky diagonal
entry is strictly positive when `S.PosDef`, obtained by evaluating the
quadratic form on the explicit nonzero vector `![-S 1 0 / S 0 0, 1, 0]`.
This proves positivity of this radicand only; it does not assume it.
-/
theorem chol3l11_radicand_pos (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    0 < S 1 1 - chol3l10 S ^ 2 := by
  let a : ℝ := - S 1 0 / S 0 0
  let v : Fin 3 → ℝ := ![a, 1, 0]
  have hv : v ≠ 0 := by
    intro h
    have h1 := congr_fun h 1
    simp [v] at h1
  have hpos : 0 < v ⬝ᵥ (S *ᵥ v) := posDef_quad_pos hS hv
  have hsymm01 : S 0 1 = S 1 0 := posDef_entry_symm hS 0 1
  have hquad : v ⬝ᵥ (S *ᵥ v) = S 1 1 - S 1 0 ^ 2 / S 0 0 := by
    rw [quad3]
    simp [a, hsymm01]
    field_simp [ne_of_gt (hS.diag_pos (i := 0))]
    ring
  rw [hquad] at hpos
  have hl00 : chol3l00 S ^ 2 = S 0 0 := chol3l00_sq S hS
  have hl00ne : chol3l00 S ≠ 0 := ne_of_gt (chol3l00_pos S hS)
  have hl10sq : chol3l10 S ^ 2 = S 1 0 ^ 2 / S 0 0 := by
    unfold chol3l10
    rw [div_pow, hl00]
  rw [hl10sq]
  exact hpos

/-- The second diagonal entry `sqrt(S 1 1 - (chol3l10 S)^2)` is strictly
positive when `S.PosDef`. This proves positivity of this constructed scalar
only; it does not prove the full Gram identity. -/
theorem chol3l11_pos (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    0 < chol3l11 S := by
  unfold chol3l11
  exact Real.sqrt_pos.mpr (chol3l11_radicand_pos S hS)

/-- The product `chol3l10 S * chol3l00 S` equals `S 1 0` when the first
diagonal entry is nonzero (in particular when `S.PosDef`). This is a
single-entry algebraic identity for the construction only. -/
theorem chol3l10_mul_l00 (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l10 S * chol3l00 S = S 1 0 := by
  unfold chol3l10
  field_simp [ne_of_gt (chol3l00_pos S hS)]

/-- The product `chol3l20 S * chol3l00 S` equals `S 2 0` when the first
diagonal entry is nonzero. This is a single-entry algebraic identity for the
construction only. -/
theorem chol3l20_mul_l00 (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l20 S * chol3l00 S = S 2 0 := by
  unfold chol3l20
  field_simp [ne_of_gt (chol3l00_pos S hS)]

/-- The square of the second Cholesky diagonal entry equals
`S 1 1 - (chol3l10 S)^2` when `S.PosDef`. This is the defining square
identity for the constructed scalar only. -/
theorem chol3l11_sq (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l11 S ^ 2 = S 1 1 - chol3l10 S ^ 2 := by
  unfold chol3l11
  exact Real.sq_sqrt (le_of_lt (chol3l11_radicand_pos S hS))

/-- The product `chol3l21 S * chol3l11 S` equals
`S 2 1 - chol3l20 S * chol3l10 S` when `S.PosDef`. This is the defining
single-entry identity for the constructed off-diagonal scalar only. -/
theorem chol3l21_mul_l11 (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l21 S * chol3l11 S = S 2 1 - chol3l20 S * chol3l10 S := by
  unfold chol3l21
  field_simp [ne_of_gt (chol3l11_pos S hS)]

/-- The right-hand-side contribution for the `(2, 1)` Gram entry:
`chol3l20 S * chol3l10 S + chol3l21 S * chol3l11 S = S 2 1`. This is a
single-entry identity for the construction only. -/
theorem chol3l20_l10_add_l21_l11 (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l20 S * chol3l10 S + chol3l21 S * chol3l11 S = S 2 1 := by
  have h := chol3l21_mul_l11 S hS
  linarith

/-- The radicand `S 2 2 - (l20)^2 - (l21)^2` of the third Cholesky diagonal
entry is strictly positive when `S.PosDef`. Positivity is obtained by
evaluating the quadratic form of `S` on the explicit nonzero vector
`![-((l10 * x1 + l20) / l00), x1, 1]` with `x1 = -l21 / l11`, making the first
two squares vanish. This proves positivity of this radicand only; it does not
assume it or use any external factorisation theorem.
-/
theorem chol3l22_radicand_pos (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    0 < S 2 2 - chol3l20 S ^ 2 - chol3l21 S ^ 2 := by
  let l00 : ℝ := chol3l00 S
  let l10 : ℝ := chol3l10 S
  let l20 : ℝ := chol3l20 S
  let l11 : ℝ := chol3l11 S
  let l21 : ℝ := chol3l21 S
  have hl00pos : 0 < l00 := chol3l00_pos S hS
  have hl11pos : 0 < l11 := chol3l11_pos S hS
  let x1 : ℝ := - l21 / l11
  let x0 : ℝ := - (l10 * x1 + l20) / l00
  let v : Fin 3 → ℝ := ![x0, x1, 1]
  have hv : v ≠ 0 := by
    intro h
    have h2 := congr_fun h 2
    simp [v] at h2
  have hpos : 0 < v ⬝ᵥ (S *ᵥ v) := posDef_quad_pos hS hv
  have hsymm01 : S 0 1 = S 1 0 := posDef_entry_symm hS 0 1
  have hsymm02 : S 0 2 = S 2 0 := posDef_entry_symm hS 0 2
  have hsymm12 : S 1 2 = S 2 1 := posDef_entry_symm hS 1 2
  have hS00 : S 0 0 = l00 ^ 2 := (chol3l00_sq S hS).symm
  have hS10 : S 1 0 = l10 * l00 := (chol3l10_mul_l00 S hS).symm
  have hS20 : S 2 0 = l20 * l00 := (chol3l20_mul_l00 S hS).symm
  have hS11 : S 1 1 = l10 ^ 2 + l11 ^ 2 := by
    have h := chol3l11_sq S hS
    linarith
  have hS21 : S 2 1 = l20 * l10 + l21 * l11 := by
    have h := chol3l21_mul_l11 S hS
    linarith
  have hx0 : l00 * x0 + l10 * x1 + l20 = 0 := by
    simp only [x0]
    field_simp [ne_of_gt hl00pos]
    ring
  have hx1 : l11 * x1 + l21 = 0 := by
    simp only [x1]
    field_simp [ne_of_gt hl11pos]
    ring
  have hquad : v ⬝ᵥ (S *ᵥ v) = S 2 2 - l20 ^ 2 - l21 ^ 2 := by
    rw [quad3]
    simp only [x0, x1, l00, l10, l20, l11, l21]
    rw [hS00, hsymm01, hsymm02, hS10, hsymm12, hS20, hS11, hS21]
    have hx0' : chol3l00 S * (- (chol3l10 S * (- chol3l21 S / chol3l11 S) +
        chol3l20 S) / chol3l00 S) +
        chol3l10 S * (- chol3l21 S / chol3l11 S) + chol3l20 S = 0 := hx0
    have hx1' : chol3l11 S * (- chol3l21 S / chol3l11 S) +
        chol3l21 S = 0 := hx1
    calc
      _ = (chol3l00 S * (- (chol3l10 S * (- chol3l21 S / chol3l11 S) +
              chol3l20 S) / chol3l00 S) +
            chol3l10 S * (- chol3l21 S / chol3l11 S) + chol3l20 S) ^ 2 +
          (chol3l11 S * (- chol3l21 S / chol3l11 S) + chol3l21 S) ^ 2 +
          (S 2 2 - chol3l20 S ^ 2 - chol3l21 S ^ 2) := by ring
      _ = S 2 2 - chol3l20 S ^ 2 - chol3l21 S ^ 2 := by
        rw [hx0', hx1']
        ring
  rw [hquad] at hpos
  exact hpos

/-- The third diagonal entry `sqrt(S 2 2 - (l20)^2 - (l21)^2)` is strictly
positive when `S.PosDef`. This proves positivity of this constructed scalar
only; it does not prove the full Gram identity. -/
theorem chol3l22_pos (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    0 < chol3l22 S := by
  unfold chol3l22
  exact Real.sqrt_pos.mpr (chol3l22_radicand_pos S hS)

/-- The square of the third Cholesky diagonal entry equals
`S 2 2 - (chol3l20 S)^2 - (chol3l21 S)^2` when `S.PosDef`. This is the
defining square identity for the constructed scalar only. -/
theorem chol3l22_sq (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3l22 S ^ 2 = S 2 2 - chol3l20 S ^ 2 - chol3l21 S ^ 2 := by
  unfold chol3l22
  exact Real.sq_sqrt (le_of_lt (chol3l22_radicand_pos S hS))

/-- The explicit `Fin 3` Cholesky matrix `chol3 S` is lower triangular for every
real `3 × 3` matrix `S`, without any positive-definiteness hypothesis. This
proves the triangular zero pattern only; positivity of the diagonal and the
Gram identity require `S.PosDef` and are proved separately. -/
theorem chol3_isLowerTriangular (S : Matrix (Fin 3) (Fin 3) ℝ) :
    (chol3 S).IsLowerTriangular := by
  intro i j hij
  have hlt : i < j := by simpa using hij
  fin_cases i <;> fin_cases j <;> simp_all [chol3]

/-- All three diagonal entries of `chol3 S` are strictly positive when
`S.PosDef`. This proves diagonal positivity of the constructed factor only; it
does not by itself prove `chol3 S * (chol3 S)ᵀ = S`. -/
theorem chol3_diag_pos (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    ∀ i, 0 < chol3 S i i := by
  intro i
  fin_cases i <;> simp [chol3, chol3l00_pos S hS, chol3l11_pos S hS, chol3l22_pos S hS]

/-- The explicit `Fin 3` Cholesky factor reproduces `S`: when `S.PosDef`,
`chol3 S * (chol3 S)ᵀ = S`. This proves the Gram identity for the explicit
factor only; it does not prove uniqueness, which is a separate theorem. -/
theorem chol3_mul_transpose (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    chol3 S * (chol3 S)ᵀ = S := by
  have hsymm01 : S 0 1 = S 1 0 := posDef_entry_symm hS 0 1
  have hsymm02 : S 0 2 = S 2 0 := posDef_entry_symm hS 0 2
  have hsymm12 : S 1 2 = S 2 1 := posDef_entry_symm hS 1 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chol3, Matrix.mul_apply, Fin.sum_univ_three,
      hsymm01, hsymm02, hsymm12] <;>
    nlinarith [chol3l00_sq S hS, chol3l11_sq S hS, chol3l22_sq S hS,
      chol3l10_mul_l00 S hS, chol3l20_mul_l00 S hS,
      chol3l20_l10_add_l21_l11 S hS]

/-- If two strictly positive real numbers have the same square, they are equal.
This is a scalar algebra fact used in the uniqueness proof; it does not claim
anything about matrices or factorisations by itself. -/
theorem eq_of_sq_eq_sq_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a ^ 2 = b ^ 2) : a = b := by
  have hfactor : (a - b) * (a + b) = 0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with hminus | hplus
  · linarith
  · linarith

/-- Uniqueness of the positive-diagonal lower-triangular Cholesky factor on
`Fin 3`: if `L` and `M` are lower triangular with positive diagonal entries
and have the same Gram form `L * Lᵀ = M * Mᵀ`, then `L = M`. This proves
uniqueness for the `Fin 3` case only; existence is provided by `chol3`.
-/
theorem chol3_unique (L M : Matrix (Fin 3) (Fin 3) ℝ)
    (hLtri : L.IsLowerTriangular) (hMtri : M.IsLowerTriangular)
    (hLpos : ∀ i, 0 < L i i) (hMpos : ∀ i, 0 < M i i)
    (hgram : L * Lᵀ = M * Mᵀ) : L = M := by
  have hL01 : L 0 1 = 0 := hLtri (by decide)
  have hL02 : L 0 2 = 0 := hLtri (by decide)
  have hL12 : L 1 2 = 0 := hLtri (by decide)
  have hM01 : M 0 1 = 0 := hMtri (by decide)
  have hM02 : M 0 2 = 0 := hMtri (by decide)
  have hM12 : M 1 2 = 0 := hMtri (by decide)
  have h00 : L 0 0 = M 0 0 := by
    have h := congr_fun (congr_fun hgram 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, hL01, hL02, hM01, hM02] at h
    exact eq_of_sq_eq_sq_of_pos (hLpos 0) (hMpos 0) (by nlinarith)
  have h10 : L 1 0 = M 1 0 := by
    have h := congr_fun (congr_fun hgram 1) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, hL01, hL02, hM01, hM02] at h
    rw [← h00] at h
    exact mul_right_cancel₀ (ne_of_gt (hLpos 0)) h
  have h20 : L 2 0 = M 2 0 := by
    have h := congr_fun (congr_fun hgram 2) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three, hL01, hL02, hM01, hM02] at h
    rw [← h00] at h
    exact mul_right_cancel₀ (ne_of_gt (hLpos 0)) h
  have h11 : L 1 1 = M 1 1 := by
    have h := congr_fun (congr_fun hgram 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hL12, hM12] at h
    rw [h10] at h
    exact eq_of_sq_eq_sq_of_pos (hLpos 1) (hMpos 1) (by nlinarith)
  have h21 : L 2 1 = M 2 1 := by
    have h := congr_fun (congr_fun hgram 2) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three, hL12, hM12] at h
    rw [h20, h10, h11] at h
    have hc : L 2 1 * M 1 1 = M 2 1 * M 1 1 := by linarith
    exact mul_right_cancel₀ (ne_of_gt (hMpos 1)) hc
  have h22 : L 2 2 = M 2 2 := by
    have h := congr_fun (congr_fun hgram 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    rw [h20, h21] at h
    exact eq_of_sq_eq_sq_of_pos (hLpos 2) (hMpos 2) (by nlinarith)
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all

/-- The explicit `chol3 S` is the unique lower-triangular factor with positive
diagonal and Gram form `S` when `S.PosDef`. This packages existence and
uniqueness for `Fin 3`; it does not extend to higher dimensions.
-/
theorem exists_unique_chol3 (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    ∃! L : Matrix (Fin 3) (Fin 3) ℝ,
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = S := by
  refine ⟨chol3 S, ⟨chol3_isLowerTriangular S, chol3_diag_pos S hS,
    chol3_mul_transpose S hS⟩, ?_⟩
  intro M hM
  exact chol3_unique M (chol3 S) hM.1 (chol3_isLowerTriangular S) hM.2.1
    (chol3_diag_pos S hS) (by rw [hM.2.2, chol3_mul_transpose S hS])

/-- The first three coordinates of a six-real parameter vector `p : Fin 6 → ℝ`,
placed on the diagonal of the `Fin 3` log-Cholesky factor. Definition only. -/
def paramDiag (p : Fin 6 → ℝ) : Fin 3 → ℝ :=
  fun i => p (Fin.castLE (by decide : 3 ≤ 6) i)

/-- The last three coordinates of `p : Fin 6 → ℝ`, placed at the strict
lower-triangular positions `(1, 0)`, `(2, 0)` and `(2, 1)` of the `Fin 3`
log-Cholesky factor; all other arguments give `0`. Definition only. -/
def paramOff (p : Fin 6 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    if i = 1 ∧ j = 0 then p 3
    else if i = 2 ∧ j = 0 then p 4
    else if i = 2 ∧ j = 1 then p 5
    else 0

/-- The `Fin 3` forward log-Cholesky factor obtained from six real parameters.
Definition only; its Gram form is positive definite and factors are unique by
the theorems below. -/
def logCholesky3 (p : Fin 6 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  logCholeskyL (paramDiag p) (paramOff p)

/-- The forward map from six real parameters to a positive-definite `3 × 3`
matrix `S`, given by the Gram form of `logCholesky3 p`. This is a definition,
not a theorem; its bijectivity is proved by `choleskyEquiv3`. -/
def paramsToSPD (p : Fin 6 → ℝ) :
    {S : Matrix (Fin 3) (Fin 3) ℝ // S.PosDef} :=
  ⟨logCholesky3 p * (logCholesky3 p)ᵀ,
    logCholeskyL_gram_posDef (paramDiag p) (paramOff p)⟩

/-- The inverse parameter extraction from a real `3 × 3` matrix `S`: logarithms
of the explicit Cholesky diagonal entries and the three strict lower entries.
Definition only; it is an inverse of `paramsToSPD` on positive-definite `S` by
the theorems below. -/
def spdToParams (S : Matrix (Fin 3) (Fin 3) ℝ) : Fin 6 → ℝ :=
  ![Real.log (chol3l00 S), Real.log (chol3l11 S), Real.log (chol3l22 S),
    chol3l10 S, chol3l20 S, chol3l21 S]

/-- Applying the explicit Cholesky construction to the Gram form of
`logCholesky3 p` returns `logCholesky3 p` itself. This proves that the
explicit construction recovers the forward factor; it does not itself claim
bijectivity of parameterisation, which uses this identity below. -/
theorem chol3_gram_logCholesky3 (p : Fin 6 → ℝ) :
    chol3 (logCholesky3 p * (logCholesky3 p)ᵀ) = logCholesky3 p := by
  have hpos : (logCholesky3 p * (logCholesky3 p)ᵀ).PosDef :=
    logCholeskyL_gram_posDef (paramDiag p) (paramOff p)
  refine chol3_unique (chol3 (logCholesky3 p * (logCholesky3 p)ᵀ))
    (logCholesky3 p) (chol3_isLowerTriangular _)
    (logCholeskyL_isLowerTriangular (paramDiag p) (paramOff p))
    (chol3_diag_pos _ hpos) ?_ ?_
  · intro i
    rw [logCholesky3, logCholeskyL_diag]
    exact Real.exp_pos _
  · exact chol3_mul_transpose _ hpos

/-- On a positive-definite matrix `S`, the forward factor built from the
extracted parameters equals the explicit Cholesky factor `chol3 S`. This
proves one inverse direction at the level of factors; it does not prove the
parameter-level inverse identities by itself. -/
theorem logCholesky3_spdToParams (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.PosDef) :
    logCholesky3 (spdToParams S) = chol3 S := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [logCholesky3, logCholeskyL, paramDiag, paramOff, spdToParams, chol3,
      Real.exp_log (chol3l00_pos S hS), Real.exp_log (chol3l11_pos S hS),
      Real.exp_log (chol3l22_pos S hS)]

/-- Extracting parameters from the Gram form of `logCholesky3 p` returns `p`.
This proves the parameter left-inverse identity only; the matrix right-inverse
identity is proved using it in `choleskyEquiv3`. -/
theorem spdToParams_paramsToSPD (p : Fin 6 → ℝ) :
    spdToParams (logCholesky3 p * (logCholesky3 p)ᵀ) = p := by
  let L : Matrix (Fin 3) (Fin 3) ℝ := logCholesky3 p
  have hchol : chol3 (L * Lᵀ) = L := chol3_gram_logCholesky3 p
  have h00 : chol3l00 (L * Lᵀ) = Real.exp (p 0) := by
    have h := congr_fun (congr_fun hchol 0) 0
    simpa [L, chol3, logCholesky3, logCholeskyL, paramDiag] using h
  have h11 : chol3l11 (L * Lᵀ) = Real.exp (p 1) := by
    have h := congr_fun (congr_fun hchol 1) 1
    simpa [L, chol3, logCholesky3, logCholeskyL, paramDiag] using h
  have h22 : chol3l22 (L * Lᵀ) = Real.exp (p 2) := by
    have h := congr_fun (congr_fun hchol 2) 2
    simpa [L, chol3, logCholesky3, logCholeskyL, paramDiag] using h
  have h10 : chol3l10 (L * Lᵀ) = p 3 := by
    have h := congr_fun (congr_fun hchol 1) 0
    simpa [L, chol3, logCholesky3, logCholeskyL, paramOff] using h
  have h20 : chol3l20 (L * Lᵀ) = p 4 := by
    have h := congr_fun (congr_fun hchol 2) 0
    simpa [L, chol3, logCholesky3, logCholeskyL, paramOff] using h
  have h21 : chol3l21 (L * Lᵀ) = p 5 := by
    have h := congr_fun (congr_fun hchol 2) 1
    simpa [L, chol3, logCholesky3, logCholeskyL, paramOff] using h
  funext k
  fin_cases k <;>
    simp [spdToParams, L, h00, h11, h22, h10, h20, h21, Real.log_exp]

/-- Bijection between six real parameters `Fin 6 → ℝ` and positive-definite
real `3 × 3` matrices, given by forward log-Cholesky Gram forms and inverse
extraction with `chol3`. This packages the `Fin 3` result only; it does not
provide a manifold structure, a higher-dimensional inverse, or a metric.
-/
def choleskyEquiv3 :
    (Fin 6 → ℝ) ≃ {S : Matrix (Fin 3) (Fin 3) ℝ // S.PosDef} where
  toFun := paramsToSPD
  invFun := fun S => spdToParams S.1
  left_inv := fun p => spdToParams_paramsToSPD p
  right_inv := fun S => by
    apply Subtype.ext
    change logCholesky3 (spdToParams S.1) * (logCholesky3 (spdToParams S.1))ᵀ = S.1
    rw [logCholesky3_spdToParams S.1 S.2, chol3_mul_transpose S.1 S.2]

/-! ## Part 3 — Covariance pushforward functoriality and congruence -/

/-- Congruence of a matrix `S` by a matrix `J`, written `J * S * Jᵀ`. This is
the algebraic form of a covariance pushforward. Definition only. -/
def pushCov {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  J * S * Jᵀ

/-- Functoriality of matrix covariance pushforward: pushing `S` by the
composite matrix `Jg * Jf` equals pushing by `Jf` and then by `Jg`. This is a
purely algebraic associativity identity; it does not involve derivatives by
itself.
-/
theorem pushCov_comp {l m n : ℕ} (Jg : Matrix (Fin l) (Fin m) ℝ)
    (Jf : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    pushCov (Jg * Jf) S = pushCov Jg (pushCov Jf S) := by
  simp [pushCov, Matrix.mul_assoc, Matrix.transpose_mul]

/-- Positive definiteness is preserved under congruence by an invertible square
matrix: for `J, S : Matrix (Fin n) (Fin n) ℝ` with `J.det ≠ 0` and `S.PosDef`,
the matrix `J * S * Jᵀ` is `Matrix.PosDef`. This proves congruence preservation
only; it does not establish that a particular Jacobian is invertible.
-/
theorem congruence_posDef {n : ℕ} (J S : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det ≠ 0) (hS : S.PosDef) : (J * S * Jᵀ).PosDef := by
  have hJunit : IsUnit J :=
    (Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hJ)
  have hinj : Function.Injective J.vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr hJunit
  have h := hS.mul_mul_conjTranspose_same (B := J) hinj
  simpa using h

/-- The pushforward of a positive-definite matrix along an invertible square
matrix is positive definite. This is a restatement of `congruence_posDef` in
the `pushCov` notation; it does not prove Jacobian invertibility itself.
-/
theorem pushCov_posDef {n : ℕ} (J S : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det ≠ 0) (hS : S.PosDef) : (pushCov J S).PosDef :=
  congruence_posDef J S hJ hS

section CovariancePushforward

variable {E F G : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- Matrix of the Fréchet derivative `fderiv ℝ f x` with respect to finite
bases indexed by `Fin (finrank ℝ ·)`. This is a definition, not a theorem; the
chosen bases are Mathlib's `Module.finBasis` and are arbitrary, not geometric.
-/
def jacobian (f : E → F) (x : E) :
    Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ E)) ℝ :=
  LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ F)
    (fderiv ℝ f x : E →ₗ[ℝ] F)

/-- Jacobian of a composition: if `f` is differentiable at `x` and `g` is
differentiable at `f x`, then the matrix of `fderiv ℝ (g ∘ f) x` is the
product of the matrices of `fderiv ℝ g (f x)` and `fderiv ℝ f x`. This proves
the chain-rule matrix identity in arbitrary finite dimensions; it does not
claim invertibility of either derivative.
-/
theorem jacobian_comp (f : E → F) (g : F → G) (x : E)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    jacobian (g ∘ f) x = jacobian g (f x) * jacobian f x := by
  unfold jacobian
  change LinearMap.toMatrix (Module.finBasis ℝ E) (Module.finBasis ℝ G)
      ((fderiv ℝ (g ∘ f) x : E →L[ℝ] G) : E →ₗ[ℝ] G) = _
  rw [fderiv_comp (x := x) hg hf]
  simp only [ContinuousLinearMap.toLinearMap_comp]
  rw [LinearMap.toMatrix_comp (Module.finBasis ℝ E) (Module.finBasis ℝ F)
    (Module.finBasis ℝ G)]

/-- Function-level covariance pushforward functoriality: for differentiable
`f : E → F` and `g : F → G`, pushing a covariance matrix `S` on `E` along
`g ∘ f` at `x` equals pushing along `f` and then along `g`. This proves the
matrix identity only; it does not assert that the derivatives are invertible
or that `S` is positive definite.
-/
theorem jacobian_pushforward_comp (f : E → F) (g : F → G) (x : E)
    (S : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pushCov (jacobian (g ∘ f) x) S =
      pushCov (jacobian g (f x)) (pushCov (jacobian f x) S) := by
  rw [jacobian_comp f g x hf hg, pushCov_comp]

/-- Explicit form of covariance pushforward functoriality: pushing `S` along
`g ∘ f` equals `Jg * (Jf * S * Jfᵀ) * Jgᵀ`, where `Jf` and `Jg` are the
matrices of `fderiv ℝ f x` and `fderiv ℝ g (f x)`. This proves only the
matrix identity; it does not assert invertibility or positive definiteness.
-/
theorem jacobian_pushforward_comp_explicit (f : E → F) (g : F → G) (x : E)
    (S : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x)) :
    pushCov (jacobian (g ∘ f) x) S =
      jacobian g (f x) * (jacobian f x * S * (jacobian f x)ᵀ) * (jacobian g (f x))ᵀ := by
  rw [jacobian_pushforward_comp f g x S hf hg]
  rfl

/-- A derivative which is a unit (equivalently, bijective) gives a Jacobian
matrix with nonzero determinant. This is the link between invertibility of
`fderiv ℝ f x` and the matrix hypothesis of `congruence_posDef`; it does not
construct an inverse matrix explicitly.
-/
theorem jacobian_det_ne_zero (f : E → E) (x : E)
    (hf : IsUnit (fderiv ℝ f x)) : (jacobian f x).det ≠ 0 := by
  unfold jacobian
  rw [LinearMap.det_toMatrix]
  have hlin : IsUnit ((fderiv ℝ f x : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap).mp hf
  have hdet : IsUnit (LinearMap.det ((fderiv ℝ f x : E →L[ℝ] E) : E →ₗ[ℝ] E)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mp hlin
  exact isUnit_iff_ne_zero.mp hdet

/-- Pushing a positive-definite covariance along a differentiable self-map
whose derivative at `x` is invertible yields a positive-definite matrix. This
proves the positivity of the pushed covariance on a single finite-dimensional
space; it does not prove any chart-transition or manifold-level statement.
-/
theorem jacobian_pushforward_posDef (f : E → E) (x : E)
    (S : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ)
    (hS : S.PosDef) (hf : IsUnit (fderiv ℝ f x)) :
    (pushCov (jacobian f x) S).PosDef :=
  pushCov_posDef (jacobian f x) S (jacobian_det_ne_zero f x hf) hS

end CovariancePushforward

end RiemannWorldCholesky
