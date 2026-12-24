import Mathlib

/-!
# Riemann-World — Lorentz hyperboloid geometry

A self-contained Mathlib module for the hyperboloid model of hyperbolic geometry
over `ℝ` in arbitrary finite dimension `n`, with curvature parameter `K > 0`.

Representation choice. A point of the hyperboloid is the subtype
`{x : ℝ × EuclideanSpace ℝ (Fin n) // -x.1 ^ 2 + ‖x.2‖ ^ 2 = -K ∧ 0 < x.1}`,
so `x.1` is the time coordinate and `x.2` is the spatial vector, required to lie
in the upper sheet (`0 < x.1`). The ambient Lorentz form is
`minkowskiInner x y = -x.1 * y.1 + ⟪x.2, y.2⟫_ℝ`.
Tangent vectors are ambient elements of `ℝ × EuclideanSpace ℝ (Fin n)` satisfying
`minkowskiInner x v = 0`.

Results: the reversed Cauchy–Schwarz inequality and its equality case; positive
definiteness of the Lorentz form on the tangent complement of a point; a
`MetricSpace` instance with `dist x y = √K * arcosh (-⟪x, y⟫_L / K)`; and the
entailment-cone preorder on the restricted spatial-norm domain `{x : κ ≤ ‖x.2‖}`.

This module does not construct manifold charts, the full Lorentz group or its
group law, a general path-length space, scene-graph hierarchies, or any empirical
or numerical claim. The cone section does not formalise any surrogate loss
function.
-/

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace RiemannWorldLorentz

variable {n : ℕ}

/-- The ambient vector space `ℝ^{1,n}`: a time coordinate paired with a spatial
vector in `EuclideanSpace ℝ (Fin n)`. This is a definition only; it carries no
metric-space structure of its own. -/
abbrev MinkowskiSpace (n : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin n)

/-- The upper hyperboloid sheet of curvature parameter `K`, represented as the
subtype `{x : ℝ × EuclideanSpace ℝ (Fin n) // -x.1 ^ 2 + ‖x.2‖ ^ 2 = -K ∧ 0 < x.1}`.
This is a definition only; it does not by itself assert existence of points. -/
abbrev Hyperboloid (K : ℝ) (n : ℕ) : Type :=
  { x : MinkowskiSpace n // -x.1 ^ 2 + ‖x.2‖ ^ 2 = -K ∧ 0 < x.1 }

/-- The ambient Lorentz (Minkowski) bilinear form:
`minkowskiInner x y = -x.1 * y.1 + ⟪x.2, y.2⟫_ℝ`. It is defined on all ambient
pairs, and hyperboloid points are used through the subtype coercion. This is a
definition, not a theorem. -/
def minkowskiInner {n : ℕ} (x y : MinkowskiSpace n) : ℝ :=
  -x.1 * y.1 + ⟪x.2, y.2⟫_ℝ

/-- For a hyperboloid point `x`, the level equation rearranged as
`x.1 ^ 2 = ‖x.2‖ ^ 2 + K`. This is an algebraic consequence of the defining
level set; it does not assert anything about the geometry of the manifold. -/
theorem x0_sq {K : ℝ} (x : Hyperboloid K n) :
    x.1.1 ^ 2 = ‖x.1.2‖ ^ 2 + K := by
  have h := x.2.1
  linarith

/-- For a hyperboloid point `x`, its time coordinate is positive. This restates
the upper-sheet condition only. -/
theorem x0_pos {K : ℝ} (x : Hyperboloid K n) : 0 < x.1.1 :=
  x.2.2

/-- The Lorentz squared norm of a hyperboloid point equals `-K`. This is a
restatement of the level equation in bilinear-form notation; it does not compute
a hyperbolic distance. -/
theorem minkowskiInner_self {K : ℝ} (x : Hyperboloid K n) :
    minkowskiInner x.1 x.1 = -K := by
  rw [minkowskiInner, real_inner_self_eq_norm_sq]
  have h := x.2.1
  nlinarith

/-- Symmetry of the ambient Lorentz form. This proves symmetry only; it does not
prove non-degeneracy or any topological property. -/
theorem minkowskiInner_comm {n : ℕ} (x y : MinkowskiSpace n) :
    minkowskiInner x y = minkowskiInner y x := by
  simp only [minkowskiInner, real_inner_comm]
  ring

/-- Additivity of the Lorentz form in its first argument. This is a bilinear
identity only; no positivity is asserted. -/
theorem minkowskiInner_add_left {n : ℕ} (x y z : MinkowskiSpace n) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp [minkowskiInner, inner_add_left]
  ring

/-- Additivity of the Lorentz form in its second argument. This is a bilinear
identity only; no positivity is asserted. -/
theorem minkowskiInner_add_right {n : ℕ} (x y z : MinkowskiSpace n) :
    minkowskiInner x (y + z) = minkowskiInner x y + minkowskiInner x z := by
  simp [minkowskiInner, inner_add_right]
  ring

/-- Homogeneity of the Lorentz form in its first argument. This is a bilinear
identity only; no positivity is asserted. -/
theorem minkowskiInner_smul_left {n : ℕ} (a : ℝ) (x y : MinkowskiSpace n) :
    minkowskiInner (a • x) y = a * minkowskiInner x y := by
  simp [minkowskiInner, inner_smul_left]
  ring

/-- Homogeneity of the Lorentz form in its second argument. This is a bilinear
identity only; no positivity is asserted. -/
theorem minkowskiInner_smul_right {n : ℕ} (a : ℝ) (x y : MinkowskiSpace n) :
    minkowskiInner x (a • y) = a * minkowskiInner x y := by
  simp [minkowskiInner, inner_smul_right]
  ring

/-- Subtraction in the first argument of the Lorentz form. This is a bilinear
identity only; no positivity is asserted. -/
theorem minkowskiInner_sub_left {n : ℕ} (x y z : MinkowskiSpace n) :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  simp [minkowskiInner, inner_sub_left]
  ring

/-- Subtraction in the second argument of the Lorentz form. This is a bilinear
identity only; no positivity is asserted. -/
theorem minkowskiInner_sub_right {n : ℕ} (x y z : MinkowskiSpace n) :
    minkowskiInner x (y - z) = minkowskiInner x y - minkowskiInner x z := by
  simp [minkowskiInner, inner_sub_right]
  ring

/-- The algebraic Cauchy–Schwarz identity used for the reversed inequality:
`(x0 * y0)^2 - (‖x_s‖ * ‖y_s‖ + K)^2 = K * (‖x_s‖ - ‖y_s‖)^2`.
It is an identity on the hyperboloid; it does not itself state an inequality. -/
theorem cs_identity {K : ℝ} (x y : Hyperboloid K n) :
    (x.1.1 * y.1.1) ^ 2 - (‖x.1.2‖ * ‖y.1.2‖ + K) ^ 2 =
      K * (‖x.1.2‖ - ‖y.1.2‖) ^ 2 := by
  have hx := x0_sq x
  have hy := x0_sq y
  have h1 : (x.1.1 * y.1.1) ^ 2 = x.1.1 ^ 2 * y.1.1 ^ 2 := by ring
  rw [h1, hx, hy]
  ring

/-- Reversed Cauchy–Schwarz inequality on the hyperboloid: for `K > 0` and two
hyperboloid points `x, y`, `minkowskiInner x y ≤ -K`.
This proves the inequality only; the equality case is the separate theorem
`reversed_cauchy_schwarz_eq_iff`. -/
theorem reversed_cauchy_schwarz {K : ℝ} (hK : 0 < K) (x y : Hyperboloid K n) :
    minkowskiInner x.1 y.1 ≤ -K := by
  have hx := x0_sq x
  have hy := x0_sq y
  have hxpos := x0_pos x
  have hypos := x0_pos y
  have hnorm : ⟪x.1.2, y.1.2⟫_ℝ ≤ ‖x.1.2‖ * ‖y.1.2‖ :=
    real_inner_le_norm _ _
  have hid := cs_identity x y
  have hst_nonneg : 0 ≤ ‖x.1.2‖ * ‖y.1.2‖ + K := by
    have h1 : 0 ≤ ‖x.1.2‖ * ‖y.1.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    linarith
  have hab_pos : 0 ≤ x.1.1 * y.1.1 := mul_nonneg hxpos.le hypos.le
  have hsq : (‖x.1.2‖ * ‖y.1.2‖ + K) ^ 2 ≤ (x.1.1 * y.1.1) ^ 2 := by
    have hs : 0 ≤ K * (‖x.1.2‖ - ‖y.1.2‖) ^ 2 :=
      mul_nonneg hK.le (sq_nonneg _)
    linarith
  have hle : ‖x.1.2‖ * ‖y.1.2‖ + K ≤ x.1.1 * y.1.1 :=
    le_of_sq_le_sq hsq hab_pos
  rw [minkowskiInner]
  linarith

/-- Equality case of reversed Cauchy–Schwarz: for `K > 0` and hyperboloid points
`x, y`, `minkowskiInner x y = -K` if and only if `x = y`.
This proves the equality characterisation only; it does not prove uniqueness of
geodesics or any other geometric statement. -/
theorem reversed_cauchy_schwarz_eq_iff {K : ℝ} (hK : 0 < K)
    (x y : Hyperboloid K n) :
    minkowskiInner x.1 y.1 = -K ↔ x = y := by
  constructor
  · intro heq
    have hnorm : ⟪x.1.2, y.1.2⟫_ℝ ≤ ‖x.1.2‖ * ‖y.1.2‖ :=
      real_inner_le_norm _ _
    have hx := x0_sq x
    have hy := x0_sq y
    have hxpos := x0_pos x
    have hypos := x0_pos y
    have hid := cs_identity x y
    have hab_pos : 0 ≤ x.1.1 * y.1.1 := mul_nonneg hxpos.le hypos.le
    have hX : ⟪x.1.2, y.1.2⟫_ℝ = x.1.1 * y.1.1 - K := by
      rw [minkowskiInner] at heq
      linarith
    have hst_ge : ‖x.1.2‖ * ‖y.1.2‖ + K ≤ x.1.1 * y.1.1 := by
      have hsq : (‖x.1.2‖ * ‖y.1.2‖ + K) ^ 2 ≤ (x.1.1 * y.1.1) ^ 2 := by
        have hs : 0 ≤ K * (‖x.1.2‖ - ‖y.1.2‖) ^ 2 :=
          mul_nonneg hK.le (sq_nonneg _)
        linarith
      exact le_of_sq_le_sq hsq hab_pos
    have hst_eq : ‖x.1.2‖ * ‖y.1.2‖ = x.1.1 * y.1.1 - K :=
      le_antisymm (by linarith) (by linarith [hnorm, hX])
    have hinner_eq : ⟪x.1.2, y.1.2⟫_ℝ = ‖x.1.2‖ * ‖y.1.2‖ := by
      rw [hX, hst_eq]
    have hxy0 : x.1.1 * y.1.1 = ‖x.1.2‖ * ‖y.1.2‖ + K := by linarith
    have hst : ‖x.1.2‖ = ‖y.1.2‖ := by
      have hzero : K * (‖x.1.2‖ - ‖y.1.2‖) ^ 2 = 0 := by
        have h := hid
        rw [hxy0] at h
        linarith
      have hKne : K ≠ 0 := ne_of_gt hK
      have hs : (‖x.1.2‖ - ‖y.1.2‖) ^ 2 = 0 :=
        (mul_eq_zero.mp hzero).resolve_left hKne
      have htmp : ‖x.1.2‖ - ‖y.1.2‖ = 0 := sq_eq_zero_iff.mp hs
      linarith
    have hsq0 : ‖x.1.2 - y.1.2‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hinner_eq, hst]
      ring
    have hxs : x.1.2 = y.1.2 :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hx0 : x.1.1 = y.1.1 := by
      have hx0sq : x.1.1 ^ 2 = y.1.1 ^ 2 := by
        rw [hx, hy, hst]
      exact (sq_eq_sq₀ hxpos.le hypos.le).mp hx0sq
    apply Subtype.ext
    exact Prod.ext hx0 hxs
  · intro hxy
    subst hxy
    exact minkowskiInner_self x

/-- Tangent-space nonnegativity: if `minkowskiInner x v = 0` for a hyperboloid point
`x` and an ambient vector `v`, then `0 ≤ minkowskiInner v v`.
This proves positive semidefiniteness of the Lorentz form on the tangent complement
of `x` only; it does not define a manifold tangent bundle. -/
theorem tangent_nonneg {K : ℝ} (hK : 0 < K) (x : Hyperboloid K n)
    (v : MinkowskiSpace n) (hv : minkowskiInner x.1 v = 0) :
    0 ≤ minkowskiInner v v := by
  have hx := x0_sq x
  have hxpos := x0_pos x
  have hinner : ⟪x.1.2, v.2⟫_ℝ = x.1.1 * v.1 := by
    rw [minkowskiInner] at hv
    linarith
  have hnorm := abs_real_inner_le_norm x.1.2 v.2
  have hsq : ⟪x.1.2, v.2⟫_ℝ ^ 2 ≤ (‖x.1.2‖ * ‖v.2‖) ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    rwa [sq_abs] at h
  have hsub : (‖x.1.2‖ ^ 2 + K) * v.1 ^ 2 ≤ ‖x.1.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
    have h1 : (‖x.1.2‖ ^ 2 + K) * v.1 ^ 2 = (x.1.1 * v.1) ^ 2 := by
      rw [← hx]
      ring
    have h2 : ‖x.1.2‖ ^ 2 * ‖v.2‖ ^ 2 = (‖x.1.2‖ * ‖v.2‖) ^ 2 := by ring
    rw [h1, h2, ← hinner]
    exact hsq
  have hkey : 0 ≤ ‖x.1.2‖ ^ 2 * (‖v.2‖ ^ 2 - v.1 ^ 2) := by
    nlinarith [hsub, mul_nonneg hK.le (sq_nonneg v.1)]
  rw [minkowskiInner, real_inner_self_eq_norm_sq]
  by_cases hs : ‖x.1.2‖ = 0
  · have hs2 : ‖x.1.2‖ ^ 2 = 0 := by simp [hs]
    have hv0 : v.1 ^ 2 = 0 := by nlinarith [hsub]
    have hv0' : v.1 = 0 := sq_eq_zero_iff.mp hv0
    rw [hv0']
    have : 0 ≤ ‖v.2‖ ^ 2 := sq_nonneg _
    nlinarith
  · have hspos : 0 < ‖x.1.2‖ ^ 2 := sq_pos_of_ne_zero hs
    have : 0 ≤ ‖v.2‖ ^ 2 - v.1 ^ 2 :=
      nonneg_of_mul_nonneg_right hkey hspos
    nlinarith

/-- Tangent-space vanishing: if `minkowskiInner x v = 0` for a hyperboloid point
`x` and an ambient vector `v`, then `minkowskiInner v v = 0` if and only if
`v = 0`. This proves strict positive definiteness on the tangent complement of
`x` only; it does not construct a manifold or a Riemannian metric. -/
theorem tangent_eq_zero_iff {K : ℝ} (hK : 0 < K) (x : Hyperboloid K n)
    (v : MinkowskiSpace n) (hv : minkowskiInner x.1 v = 0) :
    minkowskiInner v v = 0 ↔ v = 0 := by
  constructor
  · intro hvv
    have hx := x0_sq x
    have hinner : ⟪x.1.2, v.2⟫_ℝ = x.1.1 * v.1 := by
      rw [minkowskiInner] at hv
      linarith
    have hnorm := abs_real_inner_le_norm x.1.2 v.2
    have hsq : ⟪x.1.2, v.2⟫_ℝ ^ 2 ≤ (‖x.1.2‖ * ‖v.2‖) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rwa [sq_abs] at h
    have hsub : (‖x.1.2‖ ^ 2 + K) * v.1 ^ 2 ≤ ‖x.1.2‖ ^ 2 * ‖v.2‖ ^ 2 := by
      have h1 : (‖x.1.2‖ ^ 2 + K) * v.1 ^ 2 = (x.1.1 * v.1) ^ 2 := by
        rw [← hx]
        ring
      have h2 : ‖x.1.2‖ ^ 2 * ‖v.2‖ ^ 2 = (‖x.1.2‖ * ‖v.2‖) ^ 2 := by ring
      rw [h1, h2, ← hinner]
      exact hsq
    have hvv' : ‖v.2‖ ^ 2 - v.1 ^ 2 = 0 := by
      rw [minkowskiInner, real_inner_self_eq_norm_sq] at hvv
      linarith
    have hKv0 : K * v.1 ^ 2 ≤ 0 := by
      have : ‖x.1.2‖ ^ 2 * (‖v.2‖ ^ 2 - v.1 ^ 2) = 0 := by rw [hvv', mul_zero]
      nlinarith [hsub]
    have hv0 : v.1 ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < v.1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      nlinarith [mul_pos hK hpos]
    have hv0' : v.1 = 0 := sq_eq_zero_iff.mp hv0
    have hvs : ‖v.2‖ = 0 := by
      have hvs2 : ‖v.2‖ ^ 2 = 0 := by
        rw [hv0'] at hvv'
        simpa using hvv'
      exact sq_eq_zero_iff.mp hvs2
    apply Prod.ext
    · exact hv0'
    · exact norm_eq_zero.mp hvs
  · intro hvzero
    subst hvzero
    simp [minkowskiInner]


/-- Cauchy–Schwarz inequality for the Lorentz form restricted to the tangent
complement of a hyperboloid point: for `K > 0`, a hyperboloid point `y` and ambient
vectors `p, q` with `minkowskiInner y p = 0` and `minkowskiInner y q = 0`,
`(minkowskiInner p q)^2 ≤ minkowskiInner p p * minkowskiInner q q`.
This proves the inequality only on that tangent complement; it does not construct
a manifold or show that the tangent complement is closed under any further
operation. -/
theorem tangent_cauchy_schwarz {K : ℝ} (hK : 0 < K) (y : Hyperboloid K n)
    (p q : MinkowskiSpace n) (hp : minkowskiInner y.1 p = 0)
    (hq : minkowskiInner y.1 q = 0) :
    (minkowskiInner p q) ^ 2 ≤ minkowskiInner p p * minkowskiInner q q := by
  by_cases hqq : minkowskiInner q q = 0
  · have hqzero : q = 0 := (tangent_eq_zero_iff hK y q hq).mp hqq
    subst hqzero
    simp [minkowskiInner]
  · have hqpos : 0 < minkowskiInner q q :=
      lt_of_le_of_ne (tangent_nonneg hK y q hq) (Ne.symm hqq)
    let v : MinkowskiSpace n :=
      minkowskiInner q q • p - minkowskiInner p q • q
    have hv : minkowskiInner y.1 v = 0 := by
      simp only [v, minkowskiInner_sub_right, minkowskiInner_smul_right, hp, hq, mul_zero,
        sub_zero]
    have hvv_nonneg : 0 ≤ minkowskiInner v v := tangent_nonneg hK y v hv
    have hvv_eq : minkowskiInner v v =
        minkowskiInner q q *
          (minkowskiInner q q * minkowskiInner p p - (minkowskiInner p q) ^ 2) := by
      have hpq : minkowskiInner p q = minkowskiInner q p := minkowskiInner_comm p q
      simp only [v, minkowskiInner_sub_left, minkowskiInner_sub_right,
        minkowskiInner_smul_left, minkowskiInner_smul_right, hpq]
      ring
    rw [hvv_eq] at hvv_nonneg
    have hcore : 0 ≤
        minkowskiInner q q * minkowskiInner p p - (minkowskiInner p q) ^ 2 :=
      nonneg_of_mul_nonneg_right hvv_nonneg hqpos
    linarith

/-- The Lorentz hyperbolic distance on the hyperboloid:
`lorentzDist K x y = √K * arcosh (-minkowskiInner x y / K)`.
This is a definition only; the other metric-space requirements are established by separate theorems below. -/
def lorentzDist {K : ℝ} (x y : Hyperboloid K n) : ℝ :=
  Real.sqrt K * Real.arcosh (-minkowskiInner x.1 y.1 / K)

/-- The normalised inner-product argument of `lorentzDist` is at least `1` when
`K > 0`. This follows from reversed Cauchy–Schwarz and is stated only for that
argument; it does not prove the distance formula is positive definite. -/
theorem one_le_neg_inner_div {K : ℝ} (hK : 0 < K) (x y : Hyperboloid K n) :
    1 ≤ -minkowskiInner x.1 y.1 / K := by
  have h := reversed_cauchy_schwarz hK x y
  rw [le_div_iff₀ hK]
  linarith

/-- The Lorentz distance of a point from itself is zero, for `K > 0`. This proves
one metric-space requirement only; it does not prove the converse, which is
`eq_of_lorentzDist_eq_zero`. -/
theorem lorentzDist_self {K : ℝ} (hK : 0 < K) (x : Hyperboloid K n) :
    lorentzDist (K := K) x x = 0 := by
  unfold lorentzDist
  have hself := minkowskiInner_self x
  have hratio : -minkowskiInner x.1 x.1 / K = 1 := by
    rw [hself]
    field_simp [ne_of_gt hK]
  rw [hratio, Real.arcosh_zero, mul_zero]

/-- Symmetry of the Lorentz distance. This holds for every real `K` and proves
symmetry only; it does not assert nonnegativity or the triangle inequality. -/
theorem lorentzDist_comm {K : ℝ} (x y : Hyperboloid K n) :
    lorentzDist (K := K) x y = lorentzDist (K := K) y x := by
  unfold lorentzDist
  rw [minkowskiInner_comm x.1 y.1]

/-- The Lorentz distance is nonnegative for `K > 0`. This follows from
`Real.arcosh_nonneg` on the normalised argument; it does not prove the equality
case, which is `eq_of_lorentzDist_eq_zero`. -/
theorem lorentzDist_nonneg {K : ℝ} (hK : 0 < K) (x y : Hyperboloid K n) :
    0 ≤ lorentzDist (K := K) x y := by
  unfold lorentzDist
  have harc : 0 ≤ Real.arcosh (-minkowskiInner x.1 y.1 / K) :=
    Real.arcosh_nonneg (one_le_neg_inner_div hK x y)
  exact mul_nonneg (Real.sqrt_nonneg K) harc

/-- Zero distance forces equality: for `K > 0` and hyperboloid points `x, y`,
`lorentzDist K x y = 0` implies `x = y`.
This uses the equality case of reversed Cauchy–Schwarz; it does not prove
completeness, geodesic uniqueness or any topological property. -/
theorem eq_of_lorentzDist_eq_zero {K : ℝ} (hK : 0 < K) {x y : Hyperboloid K n}
    (h : lorentzDist (K := K) x y = 0) : x = y := by
  unfold lorentzDist at h
  have hsqrt : Real.sqrt K ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hK)
  have harc : Real.arcosh (-minkowskiInner x.1 y.1 / K) = 0 :=
    (mul_eq_zero.mp h).resolve_left hsqrt
  have hge1 := one_le_neg_inner_div hK x y
  have hratio : -minkowskiInner x.1 y.1 / K = 1 :=
    (Real.arcosh_eq_zero_iff hge1).mp harc
  have hmul : -minkowskiInner x.1 y.1 = K :=
    (div_eq_one_iff_eq (ne_of_gt hK)).mp hratio
  have hinner : minkowskiInner x.1 y.1 = -K := by linarith
  exact (reversed_cauchy_schwarz_eq_iff hK x y).mp hinner

/-- The triangle inequality for the Lorentz distance:
`lorentzDist K x z ≤ lorentzDist K x y + lorentzDist K y z` for `K > 0`.
The proof decomposes `x` and `z` into the tangent complement of `y`, applies
tangent Cauchy–Schwarz, and uses monotonicity of `Real.arcosh`. It proves the
triangle inequality only; it does not construct geodesics or a path-length space. -/
theorem lorentzDist_triangle {K : ℝ} (hK : 0 < K) (x y z : Hyperboloid K n) :
    lorentzDist (K := K) x z ≤
      lorentzDist (K := K) x y + lorentzDist (K := K) y z := by
  unfold lorentzDist
  set a : ℝ := -minkowskiInner x.1 y.1 / K with ha
  set b : ℝ := -minkowskiInner y.1 z.1 / K with hb
  set c : ℝ := -minkowskiInner x.1 z.1 / K with hc
  have ha1 : 1 ≤ a := one_le_neg_inner_div hK x y
  have hb1 : 1 ≤ b := one_le_neg_inner_div hK y z
  have hc1 : 1 ≤ c := one_le_neg_inner_div hK x z
  have hapos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hbpos : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hBxy : minkowskiInner x.1 y.1 = -a * K := by
    rw [ha]
    field_simp [ne_of_gt hK]
  have hByz : minkowskiInner y.1 z.1 = -b * K := by
    rw [hb]
    field_simp [ne_of_gt hK]
  have hBxz : minkowskiInner x.1 z.1 = -c * K := by
    rw [hc]
    field_simp [ne_of_gt hK]
  let p : MinkowskiSpace n := x.1 - a • y.1
  let q : MinkowskiSpace n := z.1 - b • y.1
  have hxy_comm : minkowskiInner y.1 x.1 = minkowskiInner x.1 y.1 :=
    minkowskiInner_comm y.1 x.1
  have hyz_comm : minkowskiInner y.1 z.1 = minkowskiInner z.1 y.1 :=
    minkowskiInner_comm y.1 z.1
  have hpy : minkowskiInner y.1 p = 0 := by
    simp only [p, minkowskiInner_sub_right, minkowskiInner_smul_right, hxy_comm,
      minkowskiInner_self y, hBxy]
    field_simp [ne_of_gt hK]
    ring
  have hqy : minkowskiInner y.1 q = 0 := by
    simp only [q, minkowskiInner_sub_right, minkowskiInner_smul_right,
      minkowskiInner_self y, hByz]
    field_simp [ne_of_gt hK]
    ring
  have hpp : minkowskiInner p p = K * (a ^ 2 - 1) := by
    simp only [p, minkowskiInner_sub_left, minkowskiInner_sub_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_self x,
      minkowskiInner_self y, hxy_comm, hBxy]
    ring
  have hzy_comm : minkowskiInner z.1 y.1 = minkowskiInner y.1 z.1 :=
    minkowskiInner_comm z.1 y.1
  have hqq : minkowskiInner q q = K * (b ^ 2 - 1) := by
    simp only [q, minkowskiInner_sub_left, minkowskiInner_sub_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_self z,
      minkowskiInner_self y, hzy_comm, hByz]
    ring
  have hpq : minkowskiInner p q = K * (a * b - c) := by
    simp only [p, q, minkowskiInner_sub_left, minkowskiInner_sub_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_self y,
      hBxy, hByz, hBxz]
    ring
  have hcs := tangent_cauchy_schwarz hK y p q hpy hqy
  rw [hpp, hqq, hpq] at hcs
  have hgram : (a * b - c) ^ 2 ≤ (a ^ 2 - 1) * (b ^ 2 - 1) := by
    have hK2 : 0 < K ^ 2 := sq_pos_of_pos hK
    have h1 : K ^ 2 * (a * b - c) ^ 2 ≤
        K ^ 2 * ((a ^ 2 - 1) * (b ^ 2 - 1)) := by
      nlinarith [hcs]
    exact le_of_mul_le_mul_left h1 hK2
  have ha2 : 0 ≤ a ^ 2 - 1 := by nlinarith [sq_nonneg (a - 1), ha1]
  have hb2 : 0 ≤ b ^ 2 - 1 := by nlinarith [sq_nonneg (b - 1), hb1]
  set R : ℝ := Real.sqrt (a ^ 2 - 1) with hR
  set S : ℝ := Real.sqrt (b ^ 2 - 1) with hS
  have hRnonneg : 0 ≤ R := by rw [hR]; exact Real.sqrt_nonneg _
  have hSnonneg : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  have hRS_nonneg : 0 ≤ R * S := mul_nonneg hRnonneg hSnonneg
  have hRS_sq : (R * S) ^ 2 = (a ^ 2 - 1) * (b ^ 2 - 1) := by
    rw [hR, hS, mul_pow, Real.sq_sqrt ha2, Real.sq_sqrt hb2]
  have hc_le : c - a * b ≤ R * S := by
    have hsq2 : (c - a * b) ^ 2 ≤ (R * S) ^ 2 := by
      have hseq : (c - a * b) ^ 2 = (a * b - c) ^ 2 := by ring
      rw [hseq, hRS_sq]
      exact hgram
    exact le_of_sq_le_sq hsq2 hRS_nonneg
  have hc_bound : c ≤ a * b + R * S := by linarith
  have hcosh_a : Real.cosh (Real.arcosh a) = a := Real.cosh_arcosh ha1
  have hcosh_b : Real.cosh (Real.arcosh b) = b := Real.cosh_arcosh hb1
  have hsinh_a : Real.sinh (Real.arcosh a) = R := by
    rw [hR]
    exact Real.sinh_arcosh ha1
  have hsinh_b : Real.sinh (Real.arcosh b) = S := by
    rw [hS]
    exact Real.sinh_arcosh hb1
  have hcosh_sum :
      Real.cosh (Real.arcosh a + Real.arcosh b) = a * b + R * S := by
    rw [Real.cosh_add, hcosh_a, hcosh_b, hsinh_a, hsinh_b]
  have hcosh_pos : 0 < Real.cosh (Real.arcosh a + Real.arcosh b) :=
    lt_of_lt_of_le zero_lt_one (Real.one_le_cosh _)
  have harc_le :
      Real.arcosh c ≤ Real.arcosh (Real.cosh (Real.arcosh a + Real.arcosh b)) :=
    (Real.arcosh_le_arcosh hcpos hcosh_pos).mpr (by rw [hcosh_sum]; exact hc_bound)
  have hsum_nonneg : 0 ≤ Real.arcosh a + Real.arcosh b :=
    add_nonneg (Real.arcosh_nonneg ha1) (Real.arcosh_nonneg hb1)
  have harc_le' : Real.arcosh c ≤ Real.arcosh a + Real.arcosh b := by
    have h := harc_le
    rwa [Real.arcosh_cosh hsum_nonneg] at h
  have hmul := mul_le_mul_of_nonneg_left harc_le' (Real.sqrt_nonneg K)
  calc
    Real.sqrt K * Real.arcosh c
        ≤ Real.sqrt K * (Real.arcosh a + Real.arcosh b) := hmul
    _ = Real.sqrt K * Real.arcosh a + Real.sqrt K * Real.arcosh b := by ring

/-- The `MetricSpace` instance on `Hyperboloid K n` for `K > 0`, with distance
`lorentzDist K`. The positive-curvature hypothesis is carried as a `Fact` instance.
This constructs the metric-space class only; it does not construct a manifold
structure, geodesics or a path-length metric. -/
instance instMetricSpace (K : ℝ) [Fact (0 < K)] (n : ℕ) :
    MetricSpace (Hyperboloid K n) where
  dist := fun x y => lorentzDist (K := K) x y
  dist_self := by
    intro x
    exact lorentzDist_self (Fact.out : 0 < K) x
  dist_comm := by
    intro x y
    exact lorentzDist_comm x y
  dist_triangle := by
    intro x y z
    exact lorentzDist_triangle (Fact.out : 0 < K) x y z
  eq_of_dist_eq_zero := by
    intro x y h
    exact eq_of_lorentzDist_eq_zero (Fact.out : 0 < K) h


/-! ## Entailment cones

The cone relation is stated on the hyperboloid in a cross-multiplied algebraic
form with no inverse trigonometric functions. On the domain where
`κ ≤ ‖x.2‖`, it is equivalent to the angular condition that the hyperbolic angle
between the outward radial direction at `x` and the geodesic from `x` to `y` is at
most `arcsin (κ / ‖x.2‖)`. The half-aperture `arcsin (κ / ‖x.2‖)` is undefined
when `‖x.2‖ < κ`, so the restriction is mandatory. No surrogate loss function is
formalised here. -/

/-- The scalar quantity `coneA K x y = K * y.1.1 + x.1.1 * minkowskiInner x y`
used in the cross-multiplied cone inequality. This is a definition only. -/
def coneA (K : ℝ) {n : ℕ} (x y : Hyperboloid K n) : ℝ :=
  K * y.1.1 + x.1.1 * minkowskiInner x.1 y.1

/-- Cross-multiplied algebraic form of the entailment-cone relation on the
hyperboloid: `y` lies in the cone of `x` when `coneA K x y ≥ 0` and
`κ ^ 2 * (coneA K x y) ^ 2 ≥ K * (‖x.2‖ ^ 2 - κ ^ 2) *
(‖x.2‖ ^ 2 * ‖y.2‖ ^ 2 - ⟪x.2, y.2⟫_ℝ ^ 2)`.
This is a definition, not a theorem. On the domain `κ ≤ ‖x.2‖` with `κ > 0` it is
equivalent to the angular condition with half-aperture `arcsin (κ / ‖x.2‖)`; the
aperture is undefined outside that domain. -/
def entailCone (κ K : ℝ) {n : ℕ} (x y : Hyperboloid K n) : Prop :=
  0 ≤ coneA K x y ∧
    κ ^ 2 * (coneA K x y) ^ 2 ≥
      K * (‖x.1.2‖ ^ 2 - κ ^ 2) *
        (‖x.1.2‖ ^ 2 * ‖y.1.2‖ ^ 2 - ⟪x.1.2, y.1.2⟫_ℝ ^ 2)

/-- The spatial-norm domain `{x : κ ≤ ‖x.2‖}` on which the entailment-cone
half-aperture `arcsin (κ / ‖x.2‖)` is defined. This is a definition only. -/
abbrev ConeDomain (κ K : ℝ) (n : ℕ) : Type :=
  { x : Hyperboloid K n // κ ≤ ‖x.1.2‖ }

/-- The Klein-chart spatial coordinate of a hyperboloid point:
`klein x = (1 / x.1.1) • x.1.2`. This is a definition only; it is used as an
auxiliary coordinate for proving cone transitivity. -/
def klein {K : ℝ} (x : Hyperboloid K n) : EuclideanSpace ℝ (Fin n) :=
  (1 / x.1.1) • x.1.2

/-- Rewriting of `coneA K x y` using the level equation of `x`:
`coneA K x y = x.1.1 * ⟪x.2, y.2⟫_ℝ - ‖x.2‖ ^ 2 * y.1.1`.
This is an algebraic identity only; it contains no cone inequality. -/
theorem coneA_eq {K : ℝ} (x y : Hyperboloid K n) :
    coneA K x y = x.1.1 * ⟪x.1.2, y.1.2⟫_ℝ - ‖x.1.2‖ ^ 2 * y.1.1 := by
  have hx := x0_sq x
  have hr2 : ‖x.1.2‖ ^ 2 = x.1.1 ^ 2 - K := by linarith
  rw [coneA, minkowskiInner, hr2]
  ring

/-- Squared norm of the Klein coordinate:
`‖klein x‖ ^ 2 = ‖x.2‖ ^ 2 / x.1.1 ^ 2`. This is a coordinate identity only. -/
theorem klein_norm_sq {K : ℝ} (x : Hyperboloid K n) :
    ‖klein x‖ ^ 2 = ‖x.1.2‖ ^ 2 / x.1.1 ^ 2 := by
  have hx0 : x.1.1 ≠ 0 := (x0_pos x).ne'
  have hx0pos := x0_pos x
  simp only [klein, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one hx0pos)]
  field_simp [hx0]

/-- Inner product between a Klein-chart displacement and the Klein coordinate:
`⟪klein y - klein x, klein x⟫_ℝ = coneA K x y / (x.1.1 ^ 2 * y.1.1)`.
This is a coordinate identity only. -/
theorem klein_diff_inner {K : ℝ} (x y : Hyperboloid K n) :
    ⟪klein y - klein x, klein x⟫_ℝ =
      coneA K x y / (x.1.1 ^ 2 * y.1.1) := by
  have hxpos := x0_pos x
  have hypos := x0_pos y
  have hx0 : x.1.1 ≠ 0 := hxpos.ne'
  have hy0 : y.1.1 ≠ 0 := hypos.ne'
  have hinner : ⟪y.1.2, x.1.2⟫_ℝ = ⟪x.1.2, y.1.2⟫_ℝ :=
    real_inner_comm _ _
  rw [coneA_eq]
  simp only [klein, inner_sub_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hinner, norm_smul, Real.norm_eq_abs]
  have hxinv : |1 / x.1.1| = 1 / x.1.1 := abs_of_pos (div_pos zero_lt_one hxpos)
  simp only [hxinv]
  field_simp [hx0, hy0]

/-- Squared norm of a Klein-chart displacement:
`‖klein y - klein x‖ ^ 2 = (‖y.2‖ ^ 2 * x.1.1 ^ 2 + ‖x.2‖ ^ 2 * y.1.1 ^ 2
- 2 * ⟪x.2, y.2⟫_ℝ * x.1.1 * y.1.1) / (x.1.1 ^ 2 * y.1.1 ^ 2)`.
This is a coordinate identity only. -/
theorem klein_diff_norm_sq {K : ℝ} (x y : Hyperboloid K n) :
    ‖klein y - klein x‖ ^ 2 =
      (‖y.1.2‖ ^ 2 * x.1.1 ^ 2 + ‖x.1.2‖ ^ 2 * y.1.1 ^ 2 -
          2 * ⟪x.1.2, y.1.2⟫_ℝ * x.1.1 * y.1.1) /
        (x.1.1 ^ 2 * y.1.1 ^ 2) := by
  have hxpos := x0_pos x
  have hypos := x0_pos y
  have hx0 : x.1.1 ≠ 0 := hxpos.ne'
  have hy0 : y.1.1 ≠ 0 := hypos.ne'
  rw [← real_inner_self_eq_norm_sq]
  have hinner : ⟪y.1.2, x.1.2⟫_ℝ = ⟪x.1.2, y.1.2⟫_ℝ :=
    real_inner_comm _ _
  simp only [klein, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hinner, norm_smul,
    Real.norm_eq_abs]
  have hxinv : |1 / x.1.1| = 1 / x.1.1 := abs_of_pos (div_pos zero_lt_one hxpos)
  have hyinv : |1 / y.1.1| = 1 / y.1.1 := abs_of_pos (div_pos zero_lt_one hypos)
  simp only [hxinv, hyinv]
  field_simp [hx0, hy0]
  ring


/-- Transitivity of the Euclidean quadratic cone relation at radius `μ > 0`:
for `x, y, z` in `EuclideanSpace ℝ (Fin n)` with `‖x‖, ‖y‖ ≥ μ`, if
`0 ≤ ⟪y - x, x⟫` and `⟪y - x, x⟫ ^ 2 ≥ (‖x‖ ^ 2 - μ ^ 2) * ‖y - x‖ ^ 2`, and
the same conditions hold with `(x, y)` replaced by `(y, z)`, then they hold for
`(x, z)`.
This is an auxiliary Euclidean lemma; it does not itself mention hyperboloids and
does not construct a preorder instance. -/
theorem euclid_cone_trans (μ : ℝ) (hμ : 0 < μ) (x y z : EuclideanSpace ℝ (Fin n))
    (hx : μ ≤ ‖x‖) (hy : μ ≤ ‖y‖)
    (hxy : 0 ≤ ⟪y - x, x⟫_ℝ ∧
      (⟪y - x, x⟫_ℝ) ^ 2 ≥ (‖x‖ ^ 2 - μ ^ 2) * ‖y - x‖ ^ 2)
    (hyz : 0 ≤ ⟪z - y, y⟫_ℝ ∧
      (⟪z - y, y⟫_ℝ) ^ 2 ≥ (‖y‖ ^ 2 - μ ^ 2) * ‖z - y‖ ^ 2) :
    0 ≤ ⟪z - x, x⟫_ℝ ∧
      (⟪z - x, x⟫_ℝ) ^ 2 ≥ (‖x‖ ^ 2 - μ ^ 2) * ‖z - x‖ ^ 2 := by
  have hA_nonneg : 0 ≤ ‖x‖ ^ 2 - μ ^ 2 := by
    have : μ ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hx, norm_nonneg x, hμ]
    linarith
  have hB_nonneg : 0 ≤ ‖y‖ ^ 2 - μ ^ 2 := by
    have : μ ^ 2 ≤ ‖y‖ ^ 2 := by nlinarith [hy, norm_nonneg y, hμ]
    linarith
  have hdx1 : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖y - x‖ ≤ ⟪y - x, x⟫_ℝ := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (‖x‖ ^ 2 - μ ^ 2) := Real.sqrt_nonneg _
    have hmul_nonneg : 0 ≤ Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖y - x‖ :=
      mul_nonneg hsqrt_nonneg (norm_nonneg _)
    have hsq : (Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖y - x‖) ^ 2 ≤
        ⟪y - x, x⟫_ℝ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA_nonneg]
      exact hxy.2
    exact le_of_sq_le_sq hsq hxy.1
  have hnorm_y : ‖y‖ ^ 2 =
      ‖x‖ ^ 2 + 2 * ⟪y - x, x⟫_ℝ + ‖y - x‖ ^ 2 := by
    have h := norm_add_sq_real x (y - x)
    have hy' : x + (y - x) = y := by abel
    rw [hy'] at h
    have hcomm : ⟪x, y - x⟫_ℝ = ⟪y - x, x⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at h
    linarith
  have hB_ge : (Real.sqrt (‖x‖ ^ 2 - μ ^ 2) + ‖y - x‖) ^ 2 ≤
      ‖y‖ ^ 2 - μ ^ 2 := by
    have hs : (Real.sqrt (‖x‖ ^ 2 - μ ^ 2)) ^ 2 = ‖x‖ ^ 2 - μ ^ 2 :=
      Real.sq_sqrt hA_nonneg
    nlinarith [hnorm_y, hdx1, hs]
  have hsqrtB_ge : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) + ‖y - x‖ ≤
      Real.sqrt (‖y‖ ^ 2 - μ ^ 2) := by
    have hsq : (Real.sqrt (‖x‖ ^ 2 - μ ^ 2) + ‖y - x‖) ^ 2 ≤
        (Real.sqrt (‖y‖ ^ 2 - μ ^ 2)) ^ 2 := by
      rw [Real.sq_sqrt hB_nonneg]
      exact hB_ge
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hdy1 : Real.sqrt (‖y‖ ^ 2 - μ ^ 2) * ‖z - y‖ ≤ ⟪z - y, y⟫_ℝ := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (‖y‖ ^ 2 - μ ^ 2) := Real.sqrt_nonneg _
    have hmul_nonneg : 0 ≤ Real.sqrt (‖y‖ ^ 2 - μ ^ 2) * ‖z - y‖ :=
      mul_nonneg hsqrt_nonneg (norm_nonneg _)
    have hsq : (Real.sqrt (‖y‖ ^ 2 - μ ^ 2) * ‖z - y‖) ^ 2 ≤
        ⟪z - y, y⟫_ℝ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hB_nonneg]
      exact hyz.2
    exact le_of_sq_le_sq hsq hyz.1
  have hedge : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖z - y‖ ≤ ⟪z - y, x⟫_ℝ := by
    have hxeq : x = y - (y - x) := by abel
    have hsplit : ⟪z - y, x⟫_ℝ = ⟪z - y, y⟫_ℝ - ⟪z - y, y - x⟫_ℝ := by
      have h1 : ⟪z - y, x⟫_ℝ = ⟪z - y, y - (y - x)⟫_ℝ :=
        congrArg (fun p => ⟪z - y, p⟫_ℝ) hxeq
      rw [h1, inner_sub_right]
    have hcs : ⟪z - y, y - x⟫_ℝ ≤ ‖z - y‖ * ‖y - x‖ :=
      real_inner_le_norm _ _
    have hdiff : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) ≤
        Real.sqrt (‖y‖ ^ 2 - μ ^ 2) - ‖y - x‖ := by linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff (norm_nonneg (z - y))
    have hmul' : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖z - y‖ ≤
        (Real.sqrt (‖y‖ ^ 2 - μ ^ 2) - ‖y - x‖) * ‖z - y‖ := by
      simpa [mul_comm] using hmul
    have hrhs : (Real.sqrt (‖y‖ ^ 2 - μ ^ 2) - ‖y - x‖) * ‖z - y‖ ≤
        ⟪z - y, x⟫_ℝ := by
      nlinarith [hdy1, hcs, hsplit]
    linarith
  have hfx : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖z - x‖ ≤ ⟪z - x, x⟫_ℝ := by
    have hfd : z - x = (z - y) + (y - x) := by abel
    have hinner : ⟪z - x, x⟫_ℝ = ⟪z - y, x⟫_ℝ + ⟪y - x, x⟫_ℝ := by
      rw [hfd, inner_add_left]
    have hnorm : ‖z - x‖ ≤ ‖z - y‖ + ‖y - x‖ := by
      rw [hfd]
      exact norm_add_le _ _
    have hmul := mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg (‖x‖ ^ 2 - μ ^ 2))
    have hsum : Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * (‖z - y‖ + ‖y - x‖) =
        Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖z - y‖ +
          Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖y - x‖ := by ring
    linarith [hmul, hsum, hedge, hdx1, hinner]
  have hprod_nonneg : 0 ≤ Real.sqrt (‖x‖ ^ 2 - μ ^ 2) * ‖z - x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine ⟨?_, ?_⟩
  · linarith [hprod_nonneg, hfx]
  · have hsq := pow_le_pow_left₀ hprod_nonneg hfx 2
    rwa [mul_pow, Real.sq_sqrt hA_nonneg] at hsq


/-- Equivalence between the hyperboloid cross-multiplied cone relation and the
quadratic Klein-chart condition: on `κ ≤ ‖x.2‖` with `K > 0` and `κ > 0`,
`entailCone κ K x y` is equivalent to
`0 ≤ ⟪klein y - klein x, klein x⟫_ℝ` together with
`⟪klein y - klein x, klein x⟫_ℝ ^ 2 ≥
(‖klein x‖ ^ 2 - κ ^ 2 / (K + κ ^ 2)) * ‖klein y - klein x‖ ^ 2`.
This is an algebraic/coordinate equivalence only; it does not prove the angular
interpretation involving `arcsin`. -/
theorem entailCone_iff_klein {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (x y : Hyperboloid K n) (hx : κ ≤ ‖x.1.2‖) :
    entailCone κ K x y ↔
      0 ≤ ⟪klein y - klein x, klein x⟫_ℝ ∧
      (⟪klein y - klein x, klein x⟫_ℝ) ^ 2 ≥
        (‖klein x‖ ^ 2 - κ ^ 2 / (K + κ ^ 2)) * ‖klein y - klein x‖ ^ 2 := by
  have hxpos := x0_pos x
  have hypos := x0_pos y
  have hx0 : x.1.1 ≠ 0 := hxpos.ne'
  have hy0 : y.1.1 ≠ 0 := hypos.ne'
  have hKk : 0 < K + κ ^ 2 := by nlinarith [hK, sq_nonneg κ]
  have hrpos : 0 < ‖x.1.2‖ := lt_of_lt_of_le hκ hx
  have hr2pos_raw : 0 < ‖x.1.2‖ ^ 2 := sq_pos_of_pos hrpos
  have hden1 : 0 < x.1.1 ^ 2 * y.1.1 := mul_pos (sq_pos_of_pos hxpos) hypos
  unfold entailCone
  rw [klein_diff_inner x y, klein_norm_sq x, klein_diff_norm_sq x y]
  set A : ℝ := coneA K x y with hAdef
  set r2 : ℝ := ‖x.1.2‖ ^ 2 with hr2def
  set s2 : ℝ := ‖y.1.2‖ ^ 2 with hs2def
  set X : ℝ := ⟪x.1.2, y.1.2⟫_ℝ with hXdef
  set N : ℝ := s2 * x.1.1 ^ 2 + r2 * y.1.1 ^ 2 - 2 * X * x.1.1 * y.1.1 with hNdef
  have hAeq : A = x.1.1 * X - r2 * y.1.1 := by
    rw [hAdef, hXdef, hr2def]
    exact coneA_eq x y
  have hx0sq : x.1.1 ^ 2 = r2 + K := by
    rw [hr2def]
    exact x0_sq x
  have hident : A ^ 2 + x.1.1 ^ 2 * (r2 * s2 - X ^ 2) = r2 * N := by
    rw [hAeq, hNdef]
    ring
  set E : ℝ := (K + κ ^ 2) * A ^ 2 - K * (r2 - κ ^ 2) * N with hEdef
  set H : ℝ := κ ^ 2 * A ^ 2 - K * (r2 - κ ^ 2) * (r2 * s2 - X ^ 2) with hHdef
  have hr2pos : 0 < r2 := by
    rw [hr2def]
    exact hr2pos_raw
  have hx0sqpos : 0 < x.1.1 ^ 2 := sq_pos_of_pos hxpos
  have hsign_iff : 0 ≤ A / (x.1.1 ^ 2 * y.1.1) ↔ 0 ≤ A := by
    rw [le_div_iff₀ hden1]
    simp
  have hdiff :
      (A / (x.1.1 ^ 2 * y.1.1)) ^ 2 -
        (r2 / x.1.1 ^ 2 - κ ^ 2 / (K + κ ^ 2)) *
          (N / (x.1.1 ^ 2 * y.1.1 ^ 2)) =
      E / (x.1.1 ^ 4 * y.1.1 ^ 2 * (K + κ ^ 2)) := by
    rw [hEdef]
    field_simp [hx0, hy0, ne_of_gt hKk]
    rw [hx0sq]
    ring
  have hDpos : 0 < x.1.1 ^ 4 * y.1.1 ^ 2 * (K + κ ^ 2) :=
    mul_pos (mul_pos (pow_pos hxpos 4) (pow_pos hypos 2)) hKk
  have hR2_iff :
      ((A / (x.1.1 ^ 2 * y.1.1)) ^ 2 ≥
        (r2 / x.1.1 ^ 2 - κ ^ 2 / (K + κ ^ 2)) *
          (N / (x.1.1 ^ 2 * y.1.1 ^ 2))) ↔ 0 ≤ E := by
    have hsub :
        ((A / (x.1.1 ^ 2 * y.1.1)) ^ 2 ≥
          (r2 / x.1.1 ^ 2 - κ ^ 2 / (K + κ ^ 2)) *
            (N / (x.1.1 ^ 2 * y.1.1 ^ 2))) ↔
        0 ≤ (A / (x.1.1 ^ 2 * y.1.1)) ^ 2 -
          (r2 / x.1.1 ^ 2 - κ ^ 2 / (K + κ ^ 2)) *
            (N / (x.1.1 ^ 2 * y.1.1 ^ 2)) :=
      ⟨fun h => sub_nonneg.mpr h, fun h => sub_nonneg.mp h⟩
    rw [hsub, hdiff, le_div_iff₀ hDpos]
    simp
  have hEH : r2 * E = x.1.1 ^ 2 * H := by
    rw [hEdef, hHdef]
    have hcomb : r2 * ((K + κ ^ 2) * A ^ 2 - K * (r2 - κ ^ 2) * N) -
        x.1.1 ^ 2 * (κ ^ 2 * A ^ 2 - K * (r2 - κ ^ 2) * (r2 * s2 - X ^ 2)) =
        K * (r2 - κ ^ 2) *
          (A ^ 2 + x.1.1 ^ 2 * (r2 * s2 - X ^ 2) - r2 * N) := by
      rw [hx0sq]
      ring
    have hzero : A ^ 2 + x.1.1 ^ 2 * (r2 * s2 - X ^ 2) - r2 * N = 0 := by
      linarith [hident]
    rw [hzero, mul_zero] at hcomb
    linarith [hcomb]
  have hEH_nonneg : 0 ≤ E ↔ 0 ≤ H := by
    constructor
    · intro hE0
      have h1 : 0 ≤ r2 * E := mul_nonneg hr2pos.le hE0
      rw [hEH] at h1
      exact nonneg_of_mul_nonneg_right h1 hx0sqpos
    · intro hH0
      have h1 : 0 ≤ x.1.1 ^ 2 * H := mul_nonneg hx0sqpos.le hH0
      rw [← hEH] at h1
      exact nonneg_of_mul_nonneg_right h1 hr2pos
  constructor
  · rintro ⟨hA0, hAineq⟩
    constructor
    · exact hsign_iff.mpr hA0
    · apply hR2_iff.mpr
      apply hEH_nonneg.mpr
      have hH0 : 0 ≤ H := by
        rw [hHdef]
        linarith
      exact hH0
  · rintro ⟨hsign, hineq⟩
    constructor
    · exact hsign_iff.mp hsign
    · have hE0 : 0 ≤ E := hR2_iff.mp hineq
      have hH0 : 0 ≤ H := hEH_nonneg.mp hE0
      rw [hHdef] at hH0
      linarith

/-- The Klein chart lies outside the radius `μ = κ / √(K + κ ^ 2)` on the cone
domain: for `K > 0`, `κ > 0` and `κ ≤ ‖x.2‖`,
`κ / √(K + κ ^ 2) ≤ ‖klein x‖`.
This is a norm bound only; it does not establish anything about the cone relation. -/
theorem mu_le_klein_norm {K κ : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (x : Hyperboloid K n) (hx : κ ≤ ‖x.1.2‖) :
    κ / Real.sqrt (K + κ ^ 2) ≤ ‖klein x‖ := by
  have hKk : 0 < K + κ ^ 2 := by nlinarith [hK, sq_nonneg κ]
  have hx0 := x0_pos x
  have hx0sq : x.1.1 ^ 2 = ‖x.1.2‖ ^ 2 + K := x0_sq x
  have hx0sqpos : 0 < x.1.1 ^ 2 := sq_pos_of_pos hx0
  have hnorm_nonneg : 0 ≤ ‖x.1.2‖ := norm_nonneg _
  have hκ2le : κ ^ 2 ≤ ‖x.1.2‖ ^ 2 := by nlinarith [hx, hnorm_nonneg, hκ]
  have hfrac : κ ^ 2 / (K + κ ^ 2) ≤ ‖x.1.2‖ ^ 2 / x.1.1 ^ 2 := by
    rw [div_le_div_iff₀ hKk hx0sqpos]
    nlinarith [hx0sq, hκ2le, hK]
  have hsq : (κ / Real.sqrt (K + κ ^ 2)) ^ 2 ≤ ‖klein x‖ ^ 2 := by
    rw [klein_norm_sq]
    rw [div_pow, Real.sq_sqrt hKk.le]
    exact hfrac
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Reflexivity of the entailment-cone relation on its domain: for `κ > 0` and
`x ∈ {x : κ ≤ ‖x.2‖}`, `entailCone κ K x x`.
This proves reflexivity only; it does not prove anti-symmetry or transitivity. -/
theorem entailCone_refl {κ K : ℝ} (x : ConeDomain κ K n) :
    entailCone κ K x.1 x.1 := by
  have hA0 : K * x.1.1.1 + x.1.1.1 * minkowskiInner x.1.1 x.1.1 = 0 := by
    rw [minkowskiInner_self x.1]
    ring
  have hG0 : ‖x.1.1.2‖ ^ 2 * ‖x.1.1.2‖ ^ 2 -
      ⟪x.1.1.2, x.1.1.2⟫_ℝ ^ 2 = 0 := by
    rw [real_inner_self_eq_norm_sq]
    ring
  unfold entailCone coneA
  rw [hA0]
  have hG : ‖x.1.1.2‖ ^ 2 * ‖x.1.1.2‖ ^ 2 -
      ⟪x.1.1.2, x.1.1.2⟫_ℝ ^ 2 = 0 := hG0
  rw [hG]
  constructor <;> norm_num

/-- Transitivity of the entailment-cone relation on its domain, for `K > 0` and
`κ > 0`: if `entailCone κ K x y` and `entailCone κ K y z` then
`entailCone κ K x z`.
The proof transports the relation to the Klein chart, applies
`euclid_cone_trans`, and transports back. This proves transitivity only; it does
not prove anti-symmetry or any loss-function property. -/
theorem entailCone_trans {κ K : ℝ} (hK : 0 < K) (hκ : 0 < κ)
    (x y z : ConeDomain κ K n)
    (hxy : entailCone κ K x.1 y.1) (hyz : entailCone κ K y.1 z.1) :
    entailCone κ K x.1 z.1 := by
  have hxdom : κ ≤ ‖x.1.1.2‖ := x.2
  have hydom : κ ≤ ‖y.1.1.2‖ := y.2
  have hkxy := (entailCone_iff_klein hK hκ x.1 y.1 hxdom).mp hxy
  have hkyz := (entailCone_iff_klein hK hκ y.1 z.1 hydom).mp hyz
  have hKk : 0 < K + κ ^ 2 := by nlinarith [hK, sq_nonneg κ]
  have hμ : 0 < κ / Real.sqrt (K + κ ^ 2) :=
    div_pos hκ (Real.sqrt_pos.mpr hKk)
  have hxn : κ / Real.sqrt (K + κ ^ 2) ≤ ‖klein x.1‖ :=
    mu_le_klein_norm hK hκ x.1 hxdom
  have hyn : κ / Real.sqrt (K + κ ^ 2) ≤ ‖klein y.1‖ :=
    mu_le_klein_norm hK hκ y.1 hydom
  have hμ2 : (κ / Real.sqrt (K + κ ^ 2)) ^ 2 = κ ^ 2 / (K + κ ^ 2) := by
    rw [div_pow, Real.sq_sqrt hKk.le]
  have hkxy' := hkxy
  have hkyz' := hkyz
  rw [← hμ2] at hkxy' hkyz'
  have hk_xz := euclid_cone_trans (κ / Real.sqrt (K + κ ^ 2)) hμ
    (klein x.1) (klein y.1) (klein z.1) hxn hyn hkxy' hkyz'
  rw [hμ2] at hk_xz
  exact (entailCone_iff_klein hK hκ x.1 z.1 hxdom).mpr hk_xz

/-- The entailment-cone relation as a `Preorder` instance on the restricted
domain `{x : κ ≤ ‖x.2‖}`, with `K > 0` and `κ > 0` supplied as `Fact` instances.
This constructs the preorder class only; it does not prove anti-symmetry and does
not formalise any loss function. -/
instance conePreorder (κ K : ℝ) [Fact (0 < κ)] [Fact (0 < K)] (n : ℕ) :
    Preorder (ConeDomain κ K n) where
  le := fun x y => entailCone κ K x.1 y.1
  lt := fun x y => entailCone κ K x.1 y.1 ∧ ¬ entailCone κ K y.1 x.1
  le_refl := fun x => entailCone_refl x
  le_trans := fun x y z hxy hyz =>
    entailCone_trans (Fact.out : 0 < K) (Fact.out : 0 < κ) x y z hxy hyz

end RiemannWorldLorentz
