import Std

/-!
# Riemann-World — Machine-Checked Lean 4 Proof Slice

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033
Release: v1.0.0 (authoring date 2026-12-24)
License: Evaluation & Non-Commercial Academic Attribution License.

This file is a self-contained, core-only Lean 4 (v4.36.0) verification slice
for four algebraic cores behind the Riemann-World pillars. It imports only
`Std`; it does not import Mathlib and uses exact `Rat` arithmetic, never
floating point.

Scope: every declaration below is a genuine mathematical claim checked by the
Lean kernel with no unfinished proof. The full analytic and matrix-analytic
statements are not all formalized here; each theorem's doc comment states both
what it proves and what it does not prove. See `TOOLCHAIN.md` for the scope
table and the Mathlib upgrade path.
-/

namespace RiemannWorld

/-! ## Exact rational order helpers

Core Lean 4.36.0 provides `Rat` and its ordered-field lemmas but no `ring`
tactic and no non-linear ordered-field automation. The small helpers below
derive the few order facts used by the Pillar 1 proofs from the core `Rat`
lemmas. Pure polynomial equalities are closed with core `grind`.
-/

private theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c := by
  have hab_le : a ≤ b := Rat.le_of_lt hab
  have hbc_le : b ≤ c := Rat.le_of_lt hbc
  have hac : a ≤ c := Rat.le_trans hab_le hbc_le
  refine Rat.lt_of_le_of_ne hac ?_
  intro heq
  have hba : b ≤ a := by
    rw [heq]
    exact hbc_le
  exact (Rat.lt_iff_le_and_ne.mp hab).2 (Rat.le_antisymm hab_le hba)

private theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c := by
  have hab_le : a ≤ b := Rat.le_of_lt hab
  refine Rat.lt_of_le_of_ne (Rat.le_trans hab_le hbc) ?_
  intro heq
  have hba : b ≤ a := by
    rw [heq]
    exact hbc
  exact (Rat.lt_iff_le_and_ne.mp hab).2 (Rat.le_antisymm hab_le hba)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c := by
  have hbc_le : b ≤ c := Rat.le_of_lt hbc
  refine Rat.lt_of_le_of_ne (Rat.le_trans hab hbc_le) ?_
  intro heq
  have hcb : c ≤ b := by
    rw [← heq]
    exact hab
  exact (Rat.lt_iff_le_and_ne.mp hbc).2 (Rat.le_antisymm hbc_le hcb)

private theorem rat_zero_lt_one : (0 : Rat) < 1 :=
  Rat.natCast_lt_natCast.mpr Nat.zero_lt_one

private theorem rat_one_lt_two : (1 : Rat) < 2 :=
  Rat.natCast_lt_natCast.mpr Nat.one_lt_two

private theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by grind

private theorem rat_zero_ne_one : (0 : Rat) ≠ 1 := Rat.ne_of_lt rat_zero_lt_one

private theorem rat_mul_ne_zero {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases (Rat.mul_eq_zero.mp h) with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem rat_inv_ne_zero {a : Rat} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by
  intro h
  have h1 := Rat.inv_mul_cancel a ha
  rw [h, Rat.zero_mul] at h1
  exact rat_zero_ne_one h1

private theorem rat_pos_div {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

private theorem rat_nonneg_div {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (Rat.le_of_lt (Rat.inv_pos.mpr hb))

private theorem rat_div_le_one_of_le_pos {r r0 : Rat} (hr0 : 0 < r0) (h : r ≤ r0) :
    r / r0 ≤ 1 := by
  have hinv : 0 ≤ r0⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hr0)
  have hmul : r * r0⁻¹ ≤ r0 * r0⁻¹ := Rat.mul_le_mul_of_nonneg_right h hinv
  simpa [Rat.div_def, Rat.mul_inv_cancel r0 (Rat.ne_of_gt hr0)] using hmul

private theorem rat_div_lt_one_of_lt_pos {r r0 : Rat} (hr0 : 0 < r0) (h : r0 < r) :
    r0 / r < 1 := by
  have hrpos : 0 < r := rat_lt_trans hr0 h
  exact (Rat.div_lt_iff hrpos).mpr (by simpa using h)

private theorem rat_div_le_div_of_le {a b c : Rat} (h : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt (Rat.inv_pos.mpr hc))

private theorem rat_two_sub_le_two_sub {a b : Rat} (h : b ≤ a) : 2 - a ≤ 2 - b := by
  have hn : -a ≤ -b := Rat.neg_le_neg h
  have hadd : (2 : Rat) + -a ≤ 2 + -b := (Rat.add_le_add_left (c := 2)).mpr hn
  simpa [Rat.sub_eq_add_neg] using hadd

private theorem rat_sub_lt_self_of_pos {x q : Rat} (h : 0 < q) : x - q < x := by
  have h' : x + 0 < x + q := (Rat.add_lt_add_left (c := x)).mpr h
  have hx : x < x + q := by rwa [Rat.add_zero] at h'
  exact (Rat.sub_lt_iff (a := x) (b := x) (c := q)).mpr hx

private theorem rat_one_lt_two_sub {q : Rat} (h : q < 1) : 1 < 2 - q := by
  refine (Rat.lt_sub_right_iff_add_lt (a := 1) (b := q) (c := 2)).mpr ?_
  have h' : (1 : Rat) + q < 1 + 1 := (Rat.add_lt_add_left (c := 1)).mpr h
  rwa [rat_one_add_one] at h'

private theorem rat_two_sub_sub (u : Rat) : 2 - (2 - u) = u := by grind

private theorem rat_inv_le_inv_of_pos {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  have hb : 0 < b := rat_lt_of_lt_of_le ha hab
  have hbinv : 0 ≤ b⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hb)
  have hainv : 0 ≤ a⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr ha)
  have hmul := Rat.mul_le_mul_of_nonneg_right hab (Rat.mul_nonneg hainv hbinv)
  have hl : a * (a⁻¹ * b⁻¹) = b⁻¹ := by grind
  have hr : b * (a⁻¹ * b⁻¹) = a⁻¹ := by grind
  rwa [hl, hr] at hmul

private theorem rat_mul_div_cancel_left (a b : Rat) (hb : b ≠ 0) : b * (a / b) = a := by
  rw [Rat.div_def]
  calc
    b * (a * b⁻¹) = b * (b⁻¹ * a) := by rw [Rat.mul_comm a b⁻¹]
    _ = (b * b⁻¹) * a := (Rat.mul_assoc b b⁻¹ a).symm
    _ = 1 * a := by rw [Rat.mul_inv_cancel b hb]
    _ = a := Rat.one_mul a

private theorem rat_div_div_cancel (a b : Rat) (ha : a ≠ 0) : a / (a / b) = b := by
  rw [Rat.div_def, Rat.div_def, Rat.inv_mul_rev, Rat.inv_inv]
  calc
    a * (b * a⁻¹) = a * (a⁻¹ * b) := by rw [Rat.mul_comm b a⁻¹]
    _ = (a * a⁻¹) * b := (Rat.mul_assoc a a⁻¹ b).symm
    _ = 1 * b := by rw [Rat.mul_inv_cancel a ha]
    _ = b := Rat.one_mul b

/-! ## Pillar 1 — Radial contraction profile over Rat -/

/-- The scalar radial profile of the Pillar 1 ball contraction:
`phi r0 r = r / r0` inside the chart ball (`r ≤ r0`) and
`phi r0 r = 2 - r0 / r` outside it (`r > r0`).

The ambient three-dimensional map is `x ↦ phi r0 ‖x‖ · (x / ‖x‖)`; this
file formalizes the radial factor over `Rat` only. -/
def phi (r0 r : Rat) : Rat :=
  if r ≤ r0 then r / r0 else 2 - r0 / r

/-- The proposed inverse radial profile: `u ↦ r0 * u` for `u ≤ 1` and
`u ↦ r0 / (2 - u)` for `u > 1`. -/
def phiInv (r0 u : Rat) : Rat :=
  if u ≤ 1 then r0 * u else r0 / (2 - u)

/-- Pillar 1 seam value: for nonzero `r0`, the profile at the chart radius
evaluates to `1`. Proves the value at the seam only; analytic continuity over
the reals is not formalized here. -/
theorem phi_seam_value (r0 : Rat) (hr0 : r0 ≠ 0) : phi r0 r0 = 1 := by
  have hle : r0 ≤ r0 := Rat.le_refl
  simp only [phi, ite_eq_left hle, Rat.div_def]
  exact Rat.mul_inv_cancel r0 hr0

/-- Pillar 1 left inverse: for `r0 > 0`, applying the profile and then
`phiInv` returns the original radial coordinate (in particular on `[0, ∞)`).
This is the round trip `phiInv ∘ phi = id`. -/
theorem phiInv_phi {r0 r : Rat} (hr0 : 0 < r0) : phiInv r0 (phi r0 r) = r := by
  by_cases hle : r ≤ r0
  · have hphi : phi r0 r = r / r0 := by
      simp only [phi, ite_eq_left hle]
    have hdivle : r / r0 ≤ 1 := rat_div_le_one_of_le_pos hr0 hle
    rw [hphi]
    simp only [phiInv, ite_eq_left hdivle]
    exact rat_mul_div_cancel_left r r0 (Rat.ne_of_gt hr0)
  · have hlt : r0 < r := (Rat.not_le).mp hle
    have hphi : phi r0 r = 2 - r0 / r := by
      simp only [phi, ite_eq_right hle]
    have hdivlt : r0 / r < 1 := rat_div_lt_one_of_lt_pos hr0 hlt
    have h1phi : 1 < phi r0 r := by
      rw [hphi]
      exact rat_one_lt_two_sub hdivlt
    have hnot : ¬ phi r0 r ≤ 1 := (Rat.not_le).mpr h1phi
    calc
      phiInv r0 (phi r0 r) = r0 / (2 - phi r0 r) := by
        simp only [phiInv, ite_eq_right hnot]
      _ = r0 / (2 - (2 - r0 / r)) := by rw [hphi]
      _ = r0 / (r0 / r) := by rw [rat_two_sub_sub (r0 / r)]
      _ = r := rat_div_div_cancel r0 r (Rat.ne_of_gt hr0)

/-- Pillar 1 right inverse: for `r0 > 0` and `u < 2` (in particular on the
target ball coordinate range `[0, 2)`), applying `phiInv` and then `phi`
returns `u`. Together with `phiInv_phi` this gives the two-sided inverse on
the stated domains. -/
theorem phi_phiInv {r0 u : Rat} (hr0 : 0 < r0) (hu2 : u < 2) :
    phi r0 (phiInv r0 u) = u := by
  by_cases hle : u ≤ 1
  · have hinv : phiInv r0 u = r0 * u := by
      simp only [phiInv, ite_eq_left hle]
    have hle_r0 : r0 * u ≤ r0 := by
      have h := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt hr0)
      simpa using h
    have hbranch : phi r0 (phiInv r0 u) = (r0 * u) / r0 := by
      simp only [phi, hinv, ite_eq_left hle_r0]
    rw [hbranch, Rat.mul_comm r0 u]
    exact Rat.mul_div_cancel (Rat.ne_of_gt hr0)
  · have hlt1 : 1 < u := (Rat.not_le).mp hle
    have hinv : phiInv r0 u = r0 / (2 - u) := by
      simp only [phiInv, ite_eq_right hle]
    have hdpos : 0 < 2 - u := (Rat.lt_iff_sub_pos u 2).mp hu2
    have hdlt1 : 2 - u < 1 := by
      refine (Rat.sub_lt_iff (a := 2) (b := 1) (c := u)).mpr ?_
      have h' : (1 : Rat) + 1 < 1 + u := (Rat.add_lt_add_left (c := 1)).mpr hlt1
      rwa [rat_one_add_one] at h'
    have hbranch_lt : r0 < r0 / (2 - u) := by
      refine (Rat.lt_div_iff hdpos).mpr ?_
      have h := Rat.mul_lt_mul_of_pos_left hdlt1 hr0
      simpa using h
    have hbranch_lt' : r0 < phiInv r0 u := by
      rw [hinv]
      exact hbranch_lt
    have hnot : ¬ phiInv r0 u ≤ r0 := (Rat.not_le).mpr hbranch_lt'
    calc
      phi r0 (phiInv r0 u) = 2 - r0 / phiInv r0 u := by
        simp only [phi, ite_eq_right hnot]
      _ = 2 - r0 / (r0 / (2 - u)) := by rw [hinv]
      _ = 2 - (2 - u) := by rw [rat_div_div_cancel r0 (2 - u) (Rat.ne_of_gt hr0)]
      _ = u := rat_two_sub_sub u

/-- Pillar 1 range, lower bound: on nonnegative radii and for `r0 > 0`, the
profile is nonnegative. -/
theorem phi_nonneg {r0 r : Rat} (hr0 : 0 < r0) (hr : 0 ≤ r) : 0 ≤ phi r0 r := by
  by_cases hle : r ≤ r0
  · have hphi : phi r0 r = r / r0 := by
      simp only [phi, ite_eq_left hle]
    rw [hphi]
    exact rat_nonneg_div hr hr0
  · have hlt : r0 < r := (Rat.not_le).mp hle
    have hphi : phi r0 r = 2 - r0 / r := by
      simp only [phi, ite_eq_right hle]
    have hdivlt : r0 / r < 1 := rat_div_lt_one_of_lt_pos hr0 hlt
    have h1 : 1 < 2 - r0 / r := rat_one_lt_two_sub hdivlt
    have hpos : 0 < 2 - r0 / r := rat_lt_trans rat_zero_lt_one h1
    rw [hphi]
    exact Rat.le_of_lt hpos

/-- Pillar 1 range, upper bound: for `r0 > 0`, the profile is strictly below
`2`, so the contraction lands in the open ball coordinate range `[0, 2)`. -/
theorem phi_lt_two {r0 r : Rat} (hr0 : 0 < r0) : phi r0 r < 2 := by
  by_cases hle : r ≤ r0
  · have hphi : phi r0 r = r / r0 := by
      simp only [phi, ite_eq_left hle]
    have hle1 : r / r0 ≤ 1 := rat_div_le_one_of_le_pos hr0 hle
    rw [hphi]
    exact rat_lt_of_le_of_lt hle1 rat_one_lt_two
  · have hlt : r0 < r := (Rat.not_le).mp hle
    have hphi : phi r0 r = 2 - r0 / r := by
      simp only [phi, ite_eq_right hle]
    have hrpos : 0 < r := rat_lt_trans hr0 hlt
    have hq : 0 < r0 / r := rat_pos_div hr0 hrpos
    rw [hphi]
    exact rat_sub_lt_self_of_pos (x := 2) (q := r0 / r) hq

/-- Pillar 1 inverse range: for `r0 > 0` and `0 ≤ u < 2`, the inverse
profile is nonnegative. -/
theorem phiInv_nonneg {r0 u : Rat} (hr0 : 0 < r0) (hu : 0 ≤ u) (hu2 : u < 2) :
    0 ≤ phiInv r0 u := by
  by_cases hle : u ≤ 1
  · have hinv : phiInv r0 u = r0 * u := by
      simp only [phiInv, ite_eq_left hle]
    rw [hinv]
    exact Rat.mul_nonneg (Rat.le_of_lt hr0) hu
  · have hinv : phiInv r0 u = r0 / (2 - u) := by
      simp only [phiInv, ite_eq_right hle]
    have hdpos : 0 < 2 - u := (Rat.lt_iff_sub_pos u 2).mp hu2
    rw [hinv]
    exact rat_nonneg_div (Rat.le_of_lt hr0) hdpos

/-- Pillar 1 radial monotonicity: for `r0 > 0`, the profile is monotone on
all of `Rat`, and in particular on `[0, ∞)`. -/
theorem phi_mono {r0 r1 r2 : Rat} (hr0 : 0 < r0) (h12 : r1 ≤ r2) :
    phi r0 r1 ≤ phi r0 r2 := by
  by_cases h2le : r2 ≤ r0
  · have h1le : r1 ≤ r0 := Rat.le_trans h12 h2le
    have hp1 : phi r0 r1 = r1 / r0 := by
      simp only [phi, ite_eq_left h1le]
    have hp2 : phi r0 r2 = r2 / r0 := by
      simp only [phi, ite_eq_left h2le]
    rw [hp1, hp2]
    exact rat_div_le_div_of_le h12 hr0
  · have hr2gt : r0 < r2 := (Rat.not_le).mp h2le
    by_cases h1le : r1 ≤ r0
    · have hp1 : phi r0 r1 = r1 / r0 := by
        simp only [phi, ite_eq_left h1le]
      have hp2 : phi r0 r2 = 2 - r0 / r2 := by
        simp only [phi, ite_eq_right h2le]
      have hleft : phi r0 r1 ≤ 1 := by
        rw [hp1]
        exact rat_div_le_one_of_le_pos hr0 h1le
      have hdivlt : r0 / r2 < 1 := rat_div_lt_one_of_lt_pos hr0 hr2gt
      have hright : 1 ≤ phi r0 r2 := by
        rw [hp2]
        exact Rat.le_of_lt (rat_one_lt_two_sub hdivlt)
      exact Rat.le_trans hleft hright
    · have hr1gt : r0 < r1 := (Rat.not_le).mp h1le
      have hp1 : phi r0 r1 = 2 - r0 / r1 := by
        simp only [phi, ite_eq_right h1le]
      have hp2 : phi r0 r2 = 2 - r0 / r2 := by
        simp only [phi, ite_eq_right h2le]
      rw [hp1, hp2]
      have hr1pos : 0 < r1 := rat_lt_trans hr0 hr1gt
      have hinv : r2⁻¹ ≤ r1⁻¹ := rat_inv_le_inv_of_pos hr1pos h12
      have hq : r0 / r2 ≤ r0 / r1 := by
        rw [Rat.div_def, Rat.div_def]
        exact Rat.mul_le_mul_of_nonneg_left hinv (Rat.le_of_lt hr0)
      exact rat_two_sub_le_two_sub hq

/-- Pillar 1 seam agreement of branch values: for nonzero `r0`, the value of
the inner branch `r / r0` at `r = r0` equals the value of the outer branch
`2 - r0 / r` at `r = r0`. Proves the algebraic value match only; real
analytic continuity is not formalized here. -/
theorem phi_seam_branches_agree (r0 : Rat) (hr0 : r0 ≠ 0) :
    r0 / r0 = 2 - r0 / r0 := by
  have h1 : r0 / r0 = 1 := by
    rw [Rat.div_def]
    exact Rat.mul_inv_cancel r0 hr0
  have h2 : (2 : Rat) - 1 = 1 := by grind
  rw [h1, h2]

/-- Pillar 1 algebraic seam agreement of derivative expressions: the inner
branch has formal derivative `1 / r0`, and the outer branch has formal
derivative `r0 / r0²`; the two expressions agree at `r = r0` for nonzero
`r0`. This is an algebraic identity about the two derivative expressions, not
an analytic differentiability theorem over the reals. -/
theorem phi_seam_deriv_agree (r0 : Rat) (hr0 : r0 ≠ 0) :
    (1 : Rat) / r0 = r0 / (r0 * r0) := by
  grind

/-! ## Pillar 2 — Two-by-two Gram-form closure -/

/-- A 2×2 matrix over `Rat`, stored entrywise. -/
structure Mat2 where
  a11 : Rat
  a12 : Rat
  a21 : Rat
  a22 : Rat

namespace Mat2

/-- Entrywise equality principle for 2×2 matrices (proof infrastructure for Pillar 2). -/
theorem ext_eq {A B : Mat2} (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  rcases A with ⟨a11, a12, a21, a22⟩
  rcases B with ⟨b11, b12, b21, b22⟩
  dsimp only at h11 h12 h21 h22
  rw [h11, h12, h21, h22]

/-- Matrix transpose over `Rat`. -/
def transpose (A : Mat2) : Mat2 :=
  { a11 := A.a11, a12 := A.a21, a21 := A.a12, a22 := A.a22 }

/-- Matrix multiplication over `Rat`. -/
def mul (A B : Mat2) : Mat2 :=
  { a11 := A.a11 * B.a11 + A.a12 * B.a21
    a12 := A.a11 * B.a12 + A.a12 * B.a22
    a21 := A.a21 * B.a11 + A.a22 * B.a21
    a22 := A.a21 * B.a12 + A.a22 * B.a22 }

/-- Pillar 2: the Gram matrix `L Lᵀ` of any 2×2 rational matrix is
symmetric: its transpose equals itself. This supports the Gram-form closure
behind Log-Cholesky parameterization plus Jacobian pushforward at 2×2. It does
not formalize positive-definiteness, the 3×3 case, or the parameterization. -/
theorem gram_transpose_eq (L : Mat2) :
    transpose (mul L (transpose L)) = mul L (transpose L) := by
  apply Mat2.ext_eq <;>
    simp only [Mat2.mul, Mat2.transpose] <;>
    grind

/-- Pillar 2: transpose is contravariant over 2×2 rational matrix
multiplication, `(A B)ᵀ = Bᵀ Aᵀ`. -/
theorem transpose_mul (A B : Mat2) :
    transpose (mul A B) = mul (transpose B) (transpose A) := by
  apply Mat2.ext_eq <;>
    simp only [Mat2.mul, Mat2.transpose] <;>
    grind

/-- Pillar 2: 2×2 matrix multiplication over `Rat` is associative. -/
theorem mul_assoc (A B C : Mat2) :
    mul (mul A B) C = mul A (mul B C) := by
  apply Mat2.ext_eq <;>
    simp only [Mat2.mul] <;>
    grind

/-- Pillar 2: congruence of a 2×2 Gram form is again a Gram form,
`J (L Lᵀ) Jᵀ = (J L)(J L)ᵀ`. This is the algebraic core of the Jacobian
pushforward step in the Log-Cholesky parameterization. It does not formalize
positive-definiteness (`xᵀ Σ x > 0` for nonzero `x`), the 3×3 case, or the
Log-Cholesky map itself; those remain outside the machine-checked slice. -/
theorem congruence_gram (J L : Mat2) :
    mul J (mul (mul L (transpose L)) (transpose J)) =
      mul (mul J L) (transpose (mul J L)) := by
  calc
    mul J (mul (mul L (transpose L)) (transpose J))
        = mul (mul J (mul L (transpose L))) (transpose J) := by
            rw [← mul_assoc J (mul L (transpose L)) (transpose J)]
    _ = mul (mul (mul J L) (transpose L)) (transpose J) := by
            rw [← mul_assoc J L (transpose L)]
    _ = mul (mul J L) (mul (transpose L) (transpose J)) := by
            rw [mul_assoc (mul J L) (transpose L) (transpose J)]
    _ = mul (mul J L) (transpose (mul J L)) := by
            rw [transpose_mul J L]

end Mat2

/-! ## Pillar 3 — Cayley norm conservation and Minkowski hyperboloid invariant -/

/-- A vector in exact three-dimensional rational coordinates. -/
structure Vec3 where
  x1 : Rat
  x2 : Rat
  x3 : Rat

namespace Vec3

/-- Entrywise equality principle for 3-vectors (proof infrastructure for Pillar 3). -/
theorem ext_eq {u v : Vec3} (h1 : u.x1 = v.x1) (h2 : u.x2 = v.x2)
    (h3 : u.x3 = v.x3) : u = v := by
  rcases u with ⟨u1, u2, u3⟩
  rcases v with ⟨v1, v2, v3⟩
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

/-- Vector addition. -/
def add (u v : Vec3) : Vec3 :=
  { x1 := u.x1 + v.x1, x2 := u.x2 + v.x2, x3 := u.x3 + v.x3 }

/-- Vector subtraction. -/
def sub (u v : Vec3) : Vec3 :=
  { x1 := u.x1 - v.x1, x2 := u.x2 - v.x2, x3 := u.x3 - v.x3 }

/-- Scalar multiplication. -/
def smul (c : Rat) (v : Vec3) : Vec3 :=
  { x1 := c * v.x1, x2 := c * v.x2, x3 := c * v.x3 }

/-- Euclidean dot product. -/
def dot (u v : Vec3) : Rat :=
  u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3

/-- Pillar 3: the Euclidean dot product is symmetric. -/
theorem dot_comm (u v : Vec3) : dot u v = dot v u := by
  simp only [dot]
  grind

/-- Pillar 3: vector addition is associative. -/
theorem add_assoc (u v w : Vec3) : add (add u v) w = add u (add v w) := by
  apply Vec3.ext_eq <;> simp only [add] <;> grind

/-- Pillar 3: vector addition is commutative. -/
theorem add_comm (u v : Vec3) : add u v = add v u := by
  apply Vec3.ext_eq <;> simp only [add] <;> grind

/-- Pillar 3: subtracting then adding back a vector returns the original vector. -/
theorem sub_add_cancel (u v : Vec3) : add (sub u v) v = u := by
  apply Vec3.ext_eq <;> simp only [add, sub] <;> grind

/-- Pillar 3: cancelling a left summand under subtraction. -/
theorem add_sub_cancel_left (v w : Vec3) : sub (add v w) v = w := by
  apply Vec3.ext_eq <;> simp only [add, sub] <;> grind

/-- Pillar 3: scalar multiplication distributes over vector addition. -/
theorem smul_add (c : Rat) (u v : Vec3) :
    smul c (add u v) = add (smul c u) (smul c v) := by
  apply Vec3.ext_eq <;> simp only [smul, add] <;> grind

/-- Squared Euclidean norm. -/
def normSq (v : Vec3) : Rat := dot v v

end Vec3

/-- A generator of `so(3)` in exact rational coordinates, stored as the three
independent entries of the skew-symmetric matrix
`[[0, a12, a13], [-a12, 0, a23], [-a13, -a23, 0]]`. -/
structure Skew3 where
  a12 : Rat
  a13 : Rat
  a23 : Rat

namespace Skew3

/-- Multiplication of a 3-vector by the skew-symmetric matrix represented by a
`Skew3` generator. -/
def mulVec (A : Skew3) (v : Vec3) : Vec3 :=
  { x1 := A.a12 * v.x2 + A.a13 * v.x3
    x2 := -A.a12 * v.x1 + A.a23 * v.x3
    x3 := -A.a13 * v.x1 + -A.a23 * v.x2 }

/-- Pillar 3: linearity of the skew generator action over vector addition. -/
theorem mulVec_add (A : Skew3) (u v : Vec3) :
    mulVec A (Vec3.add u v) = Vec3.add (mulVec A u) (mulVec A v) := by
  apply Vec3.ext_eq <;> simp only [Skew3.mulVec, Vec3.add] <;> grind

/-- Pillar 3: the defining algebraic property of a skew-symmetric generator:
for every vector `w`, the quadratic form `wᵀ A w` vanishes. -/
theorem dot_mulVec_self_eq_zero (A : Skew3) (w : Vec3) :
    Vec3.dot w (mulVec A w) = 0 := by
  simp only [Vec3.dot, Skew3.mulVec]
  grind

end Skew3

/-- Pillar 3 (core step): for a 3-dimensional skew-symmetric generator `A`
over `Rat`, a step `h`, and vectors `y, z`, the Cayley defining relation
`y - z = h • A (y + z)` implies exact Euclidean norm conservation
`‖y‖² = ‖z‖²`.

This is the algebraic heart of norm conservation for the Cayley step
`U(Δt) = (I - ½ΔtA)⁻¹(I + ½ΔtA)`. It does not prove that
`I - ½ΔtA` is invertible (see `cayley_step_norm_conservation` for the
explicit inverse-hypothesis form), and it does not formalize matrix norms or a
matrix Cayley operator. -/
theorem cayley_core_norm_conservation
    (A : Skew3) (h : Rat) (y z : Vec3)
    (hstep : Vec3.sub y z = Vec3.smul h (Skew3.mulVec A (Vec3.add y z))) :
    Vec3.dot y y = Vec3.dot z z := by
  let w : Vec3 := Vec3.add y z
  have hkey : Vec3.dot w (Skew3.mulVec A w) = 0 :=
    Skew3.dot_mulVec_self_eq_zero A w
  have hexpand : Vec3.dot y y - Vec3.dot z z = Vec3.dot (Vec3.sub y z) w := by
    dsimp only [w]
    simp only [Vec3.dot, Vec3.sub, Vec3.add, Rat.sub_eq_add_neg]
    grind
  rw [hstep] at hexpand
  have hsmul :
      Vec3.dot (Vec3.smul h (Skew3.mulVec A w)) w =
        h * Vec3.dot (Skew3.mulVec A w) w := by
    simp only [Vec3.dot, Vec3.smul]
    grind
  have hkey' : Vec3.dot (Skew3.mulVec A w) w = 0 := by
    rw [Vec3.dot_comm (Skew3.mulVec A w) w]
    exact hkey
  rw [hsmul, hkey', Rat.mul_zero] at hexpand
  have hzero : Vec3.dot y y + -Vec3.dot z z = 0 := by
    simpa [Rat.sub_eq_add_neg] using hexpand
  have hcancel : Vec3.dot z z + -Vec3.dot z z = 0 := Rat.add_neg_cancel _
  exact Rat.add_right_cancel (-Vec3.dot z z) (hzero.trans hcancel.symm)

/-- Pillar 3 (Cayley step with explicit inverse hypothesis): let `G` be a
right inverse (section) of `I - (dt / 2) • A`, that is,
`(I - (dt / 2) A) (G u) = u` for all `u`. Then the forward Cayley step
`y = G ((I + (dt / 2) A) z)` preserves the Euclidean norm squared:
`‖y‖² = ‖z‖²`.

Invertibility of `I - (dt / 2) A` is an explicit hypothesis here; the file
does not prove that such a `G` exists, does not construct the matrix inverse,
and does not treat the full 32-dimensional or SE(3) flow. -/
theorem cayley_step_norm_conservation
    (A : Skew3) (dt : Rat) (G : Vec3 → Vec3) (z : Vec3)
    (hG : ∀ u : Vec3,
      Vec3.sub (G u) (Vec3.smul (dt / 2) (Skew3.mulVec A (G u))) = u) :
    Vec3.dot (G (Vec3.add z (Vec3.smul (dt / 2) (Skew3.mulVec A z))))
      (G (Vec3.add z (Vec3.smul (dt / 2) (Skew3.mulVec A z)))) =
      Vec3.dot z z := by
  let c : Rat := dt / 2
  let u : Vec3 := Vec3.add z (Vec3.smul c (Skew3.mulVec A z))
  let y : Vec3 := G u
  have hu : Vec3.sub y (Vec3.smul c (Skew3.mulVec A y)) = u := hG u
  have hy : y = Vec3.add z
      (Vec3.add (Vec3.smul c (Skew3.mulVec A z)) (Vec3.smul c (Skew3.mulVec A y))) := by
    have h := congrArg (fun v => Vec3.add v (Vec3.smul c (Skew3.mulVec A y))) hu
    have hl : Vec3.add (Vec3.sub y (Vec3.smul c (Skew3.mulVec A y)))
        (Vec3.smul c (Skew3.mulVec A y)) = y := Vec3.sub_add_cancel y _
    rw [hl] at h
    calc
      y = Vec3.add u (Vec3.smul c (Skew3.mulVec A y)) := h
      _ = Vec3.add (Vec3.add z (Vec3.smul c (Skew3.mulVec A z)))
            (Vec3.smul c (Skew3.mulVec A y)) := by dsimp only [u]
      _ = Vec3.add z (Vec3.add (Vec3.smul c (Skew3.mulVec A z))
            (Vec3.smul c (Skew3.mulVec A y))) :=
            Vec3.add_assoc z (Vec3.smul c (Skew3.mulVec A z))
              (Vec3.smul c (Skew3.mulVec A y))
  have hsub : Vec3.sub y z =
      Vec3.add (Vec3.smul c (Skew3.mulVec A z)) (Vec3.smul c (Skew3.mulVec A y)) := by
    have hcong := congrArg (fun v => Vec3.sub v z) hy
    have hcancel : Vec3.sub (Vec3.add z
        (Vec3.add (Vec3.smul c (Skew3.mulVec A z))
          (Vec3.smul c (Skew3.mulVec A y)))) z =
        Vec3.add (Vec3.smul c (Skew3.mulVec A z)) (Vec3.smul c (Skew3.mulVec A y)) :=
      Vec3.add_sub_cancel_left z
        (Vec3.add (Vec3.smul c (Skew3.mulVec A z)) (Vec3.smul c (Skew3.mulVec A y)))
    exact hcong.trans hcancel
  have hstep : Vec3.sub y z = Vec3.smul c (Skew3.mulVec A (Vec3.add y z)) := by
    calc
      Vec3.sub y z
          = Vec3.add (Vec3.smul c (Skew3.mulVec A z)) (Vec3.smul c (Skew3.mulVec A y)) := hsub
      _ = Vec3.smul c (Vec3.add (Skew3.mulVec A z) (Skew3.mulVec A y)) := by
            rw [← Vec3.smul_add]
      _ = Vec3.smul c (Skew3.mulVec A (Vec3.add z y)) := by
            rw [← Skew3.mulVec_add]
      _ = Vec3.smul c (Skew3.mulVec A (Vec3.add y z)) := by
            rw [Vec3.add_comm z y]
  exact cayley_core_norm_conservation A c y z hstep

/-- Pillar 3 / Pillar 4 hyperboloid invariant: writing `x = (x0, xs)` with
`x0` the time coordinate and `xs` the spatial part, if
`x0² = ‖xs‖² + K` then the Minkowski form satisfies
`-x0² + ‖xs‖² = -K`. This proves the algebraic invariance of the hyperboloid
level, not the existence of points, not the 32-dimensional `L_K^{32}`
manifold, and not its entailment-cone geometry. -/
theorem minkowski_hyperboloid_invariant
    (x0 K : Rat) (xs : Vec3)
    (h : x0 * x0 = Vec3.dot xs xs + K) :
    -(x0 * x0) + Vec3.dot xs xs = -K := by
  grind

/-! ## Pillar 5 — Projective horizon ratio and shifted-crop frustum equivalence -/

/-- Pinhole projection of a point at depth `Z` and height `Y` to the vertical
image coordinate `v = cy + f · Y / Z`, where `f` is the focal length and
`cy` is the principal row (the horizon row for a level camera). -/
def projectV (f cy Y Z : Rat) : Rat := cy + f * Y / Z

/-- Pillar 5 horizon-ratio depth identity: for a pinhole camera with nonzero
focal length `f`, two points at the same nonzero height `Y` and nonzero
depths `Z1`, `Z2`, the ratio of depths equals the ratio of the
corresponding vertical offsets from the horizon row (with the two points
crossed, because vertical offset is inversely proportional to depth):
`Z1 / Z2 = (v2 - cy) / (v1 - cy)`.

This is the scalar depth-order core. It does not formalize the camera
rotation, lens distortion, principal-point calibration, or the full
multi-point projective scaffold. -/
theorem horizon_ratio_depth
    (f cy Y Z1 Z2 : Rat) (hf : f ≠ 0) (hY : Y ≠ 0)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) :
    Z1 / Z2 = (projectV f cy Y Z2 - cy) / (projectV f cy Y Z1 - cy) := by
  have hoff : ∀ Z : Rat, projectV f cy Y Z - cy = f * Y / Z := by
    intro Z
    simp only [projectV]
    rw [Rat.add_comm cy (f * Y / Z)]
    exact Rat.add_sub_cancel
  have hfY : f * Y ≠ 0 := rat_mul_ne_zero hf hY
  have hfZ1 : f * Y / Z1 ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero hfY (rat_inv_ne_zero hZ1)
  have hfZ2 : f * Y / Z2 ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero hfY (rat_inv_ne_zero hZ2)
  rw [hoff Z1, hoff Z2]
  grind

/-- Pillar 5 horizon-ratio, offset form: under the same hypotheses,
`(v1 - cy) / (v2 - cy) = Z2 / Z1`. -/
theorem horizon_offset_ratio
    (f cy Y Z1 Z2 : Rat) (hf : f ≠ 0) (hY : Y ≠ 0)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) :
    (projectV f cy Y Z1 - cy) / (projectV f cy Y Z2 - cy) = Z2 / Z1 := by
  have hoff : ∀ Z : Rat, projectV f cy Y Z - cy = f * Y / Z := by
    intro Z
    simp only [projectV]
    rw [Rat.add_comm cy (f * Y / Z)]
    exact Rat.add_sub_cancel
  have hfY : f * Y ≠ 0 := rat_mul_ne_zero hf hY
  have hfZ1 : f * Y / Z1 ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero hfY (rat_inv_ne_zero hZ1)
  have hfZ2 : f * Y / Z2 ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero hfY (rat_inv_ne_zero hZ2)
  rw [hoff Z1, hoff Z2]
  grind

/-- Pillar 5 horizon-ratio invariance under a vertical image change
`v ↦ a · v + s` with `a ≠ 0` (a vertical crop, rescale, or shift). The
vertical offsets from the shifted horizon row are

`(a · v + s) - (a · cy + s) = a · (v - cy)`,

so the common factor `a` cancels and the depth/offset ratio is unchanged and
still equals `Z2 / Z1`. This is the scalar crop-shift invariance statement;
it does not treat non-affine lens warps. -/
theorem horizon_ratio_crop_shift_invariant
    (f cy Y Z1 Z2 a s : Rat) (hf : f ≠ 0) (hY : Y ≠ 0)
    (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (ha : a ≠ 0) :
    ((a * projectV f cy Y Z1 + s) - (a * cy + s)) /
      ((a * projectV f cy Y Z2 + s) - (a * cy + s)) = Z2 / Z1 := by
  have hoff : ∀ Z : Rat, projectV f cy Y Z - cy = f * Y / Z := by
    intro Z
    simp only [projectV]
    rw [Rat.add_comm cy (f * Y / Z)]
    exact Rat.add_sub_cancel
  have hshift : ∀ Z : Rat,
      (a * projectV f cy Y Z + s) - (a * cy + s) = a * (f * Y / Z) := by
    intro Z
    rw [← hoff Z]
    grind
  have hfY : f * Y ≠ 0 := rat_mul_ne_zero hf hY
  have hfZ1 : f * Y / Z1 ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero hfY (rat_inv_ne_zero hZ1)
  have hfZ2 : f * Y / Z2 ≠ 0 := by
    rw [Rat.div_def]
    exact rat_mul_ne_zero hfY (rat_inv_ne_zero hZ2)
  have haf1 : a * (f * Y / Z1) ≠ 0 := rat_mul_ne_zero ha hfZ1
  have haf2 : a * (f * Y / Z2) ≠ 0 := rat_mul_ne_zero ha hfZ2
  rw [hshift Z1, hshift Z2]
  grind

/-- A 3×3 homogeneous matrix over `Rat`, stored entrywise. -/
structure Mat3 where
  m11 : Rat
  m12 : Rat
  m13 : Rat
  m21 : Rat
  m22 : Rat
  m23 : Rat
  m31 : Rat
  m32 : Rat
  m33 : Rat

namespace Mat3

/-- Entrywise equality principle for 3×3 matrices (proof infrastructure for Pillar 5). -/
theorem ext_eq {A B : Mat3}
    (h11 : A.m11 = B.m11) (h12 : A.m12 = B.m12) (h13 : A.m13 = B.m13)
    (h21 : A.m21 = B.m21) (h22 : A.m22 = B.m22) (h23 : A.m23 = B.m23)
    (h31 : A.m31 = B.m31) (h32 : A.m32 = B.m32) (h33 : A.m33 = B.m33) :
    A = B := by
  rcases A with ⟨a11, a12, a13, a21, a22, a23, a31, a32, a33⟩
  rcases B with ⟨b11, b12, b13, b21, b22, b23, b31, b32, b33⟩
  dsimp only at h11 h12 h13 h21 h22 h23 h31 h32 h33
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]

/-- 3×3 matrix multiplication over `Rat`. -/
def mul (A B : Mat3) : Mat3 :=
  { m11 := A.m11 * B.m11 + A.m12 * B.m21 + A.m13 * B.m31
    m12 := A.m11 * B.m12 + A.m12 * B.m22 + A.m13 * B.m32
    m13 := A.m11 * B.m13 + A.m12 * B.m23 + A.m13 * B.m33
    m21 := A.m21 * B.m11 + A.m22 * B.m21 + A.m23 * B.m31
    m22 := A.m21 * B.m12 + A.m22 * B.m22 + A.m23 * B.m32
    m23 := A.m21 * B.m13 + A.m22 * B.m23 + A.m23 * B.m33
    m31 := A.m31 * B.m11 + A.m32 * B.m21 + A.m33 * B.m31
    m32 := A.m31 * B.m12 + A.m32 * B.m22 + A.m33 * B.m32
    m33 := A.m31 * B.m13 + A.m32 * B.m23 + A.m33 * B.m33 }

/-- Pillar 5 master pinhole intrinsics in homogeneous coordinates,
`[[f, 0, cx], [0, f, cy], [0, 0, 1]]`. -/
def kMaster (f cx cy : Rat) : Mat3 :=
  { m11 := f, m12 := 0, m13 := cx
    m21 := 0, m22 := f, m23 := cy
    m31 := 0, m32 := 0, m33 := 1 }

/-- Pillar 5 shifted-crop operator `S_crop`: acting on homogeneous image vectors
as `p ↦ (s · p_x - ox, s · p_y - oy, 1)`, that is, scale by `s` and then
translate by `(-ox, -oy)`. -/
def sCrop (s ox oy : Rat) : Mat3 :=
  { m11 := s, m12 := 0, m13 := -ox
    m21 := 0, m22 := s, m23 := -oy
    m31 := 0, m32 := 0, m33 := 1 }

/-- Pillar 5 ROI pinhole intrinsics induced by the shifted crop: scaled focal length
`s · f` and shifted principal coordinates `s · cx - ox`, `s · cy - oy`. -/
def kRoi (f cx cy s ox oy : Rat) : Mat3 :=
  { m11 := s * f, m12 := 0, m13 := s * cx - ox
    m21 := 0, m22 := s * f, m23 := s * cy - oy
    m31 := 0, m32 := 0, m33 := 1 }

/-- Pillar 5, shifted-crop intrinsics factorization:
`K_roi = S_crop · K_master` for all rational parameters. -/
theorem kRoi_eq_sCrop_mul_kMaster (f cx cy s ox oy : Rat) :
    kRoi f cx cy s ox oy = mul (sCrop s ox oy) (kMaster f cx cy) := by
  apply Mat3.ext_eq <;>
    simp only [kRoi, sCrop, kMaster, Mat3.mul] <;>
    grind

/-- Pillar 5, shifted-crop collinear frustum equivalence:
`K_roi · R = S_crop · K_master · R` for an arbitrary 3×3 rational matrix
`R` and all rational camera/crop parameters. This is the exact matrix identity
for the shifted-crop (scale plus translation) case.

It does not formalize the general off-axis frustum with independent skew or
anisotropic ROI intrinsics, lens distortion, non-linear resampling, or a
geometric proof that the two cameras see the same rays; it proves the stated
algebraic matrix identity only. -/
theorem frustum_crop_equivalence (R : Mat3) (f cx cy s ox oy : Rat) :
    mul (kRoi f cx cy s ox oy) R =
      mul (sCrop s ox oy) (mul (kMaster f cx cy) R) := by
  rw [kRoi_eq_sCrop_mul_kMaster f cx cy s ox oy]
  apply Mat3.ext_eq <;>
    simp only [sCrop, kMaster, Mat3.mul] <;>
    grind

end Mat3

end RiemannWorld
