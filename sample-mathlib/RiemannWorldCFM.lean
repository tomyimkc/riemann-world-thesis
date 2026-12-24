import Mathlib

/-!
# Conditional flow matching: ambient componentwise trajectory identities

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This is a self-contained Mathlib module for the ambient kinematics of the
conditional flow matching interpolation on three factor manifolds: the unit
sphere, the Lorentz hyperboloid, and the rotation group. It imports only
`Mathlib` and does not depend on `RiemannWorldMathlib` or any sibling
module.

The trajectories and logarithms below are explicit ambient trigonometric and
hyperbolic formulas. Nothing here is proved through `Mathlib.Geometry.Manifold`,
charts, `ModelWithCorners`, or measure theory; no measure-theoretic statement
about the conditional flow matching objective is formalised.

The module proves:

1. Sphere factor: the explicit geodesic interpolation on unit vectors away
   from the antipodal cut locus, and its derivative identity with the explicit
   spherical logarithm.
2. Hyperboloid factor: the explicit geodesic interpolation on the Lorentz
   hyperboloid with `cosh`/`sinh`, and its derivative identity with the
   explicit hyperbolic logarithm. No cut-locus restriction is needed because
   the hyperboloid is Hadamard.
3. Rotation factor: Rodrigues rotation curves in `SO(3)`, the body-frame
   velocity identity with the explicit matrix logarithm for rotation angle
   below `Real.pi`, and a doc-comment caveat about `SE(3)`.
4. Product statement: the componentwise velocity identity for a product of
   the three factors.

Every theorem carries a doc comment stating what it proves and what it does
not prove.
-/

noncomputable section

open scoped BigOperators

namespace RiemannWorldCFM

/-! ## General scalar-times-vector derivative helpers -/

/-- Derivative of the trigonometric interpolation
`tau ↦ cos (tau * theta) • a + sin (tau * theta) • b` in any real normed
space. What this proves: the elementary chain-rule derivative formula. What
it does not prove: anything about a specific manifold, norm conservation, or
a specific choice of `a` and `b`. -/
lemma hasDerivAt_cos_sin_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (theta t : ℝ) :
    HasDerivAt (fun tau : ℝ => Real.cos (tau * theta) • a + Real.sin (tau * theta) • b)
      ((-(Real.sin (t * theta) * theta)) • a + (Real.cos (t * theta) * theta) • b) t := by
  have harg : HasDerivAt (fun tau : ℝ => tau * theta) theta t := by
    simpa using (hasDerivAt_id t).mul_const theta
  have hcos : HasDerivAt (fun tau : ℝ => Real.cos (tau * theta))
      (-(Real.sin (t * theta) * theta)) t := by
    have h := (Real.hasDerivAt_cos (t * theta)).comp t harg
    simpa [Function.comp_def] using h
  have hsin : HasDerivAt (fun tau : ℝ => Real.sin (tau * theta))
      (Real.cos (t * theta) * theta) t := by
    have h := (Real.hasDerivAt_sin (t * theta)).comp t harg
    simpa [Function.comp_def] using h
  have h1 := hcos.smul_const a
  have h2 := hsin.smul_const b
  have h : HasDerivAt
      ((fun y : ℝ => Real.cos (y * theta) • a) +
        (fun y : ℝ => Real.sin (y * theta) • b))
      ((-(Real.sin (t * theta) * theta)) • a + (Real.cos (t * theta) * theta) • b) t :=
    h1.add h2
  have hfun : ((fun y : ℝ => Real.cos (y * theta) • a) +
      (fun y : ℝ => Real.sin (y * theta) • b)) =
      (fun tau : ℝ => Real.cos (tau * theta) • a + Real.sin (tau * theta) • b) := by
    funext tau
    rfl
  rw [hfun] at h
  exact h

/-- Derivative of the hyperbolic interpolation
`tau ↦ cosh (tau * d) • a + sinh (tau * d) • b` in any real normed space.
What this proves: the elementary chain-rule derivative formula. What it does
not prove: anything about a specific manifold, the Lorentz form, or a
specific choice of `a` and `b`. -/
lemma hasDerivAt_cosh_sinh_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) (d t : ℝ) :
    HasDerivAt (fun tau : ℝ => Real.cosh (tau * d) • a + Real.sinh (tau * d) • b)
      ((Real.sinh (t * d) * d) • a + (Real.cosh (t * d) * d) • b) t := by
  have harg : HasDerivAt (fun tau : ℝ => tau * d) d t := by
    simpa using (hasDerivAt_id t).mul_const d
  have hcosh : HasDerivAt (fun tau : ℝ => Real.cosh (tau * d))
      (Real.sinh (t * d) * d) t := by
    have h := (Real.hasDerivAt_cosh (t * d)).comp t harg
    simpa [Function.comp_def] using h
  have hsinh : HasDerivAt (fun tau : ℝ => Real.sinh (tau * d))
      (Real.cosh (t * d) * d) t := by
    have h := (Real.hasDerivAt_sinh (t * d)).comp t harg
    simpa [Function.comp_def] using h
  have h1 := hcosh.smul_const a
  have h2 := hsinh.smul_const b
  have h : HasDerivAt
      ((fun y : ℝ => Real.cosh (y * d) • a) +
        (fun y : ℝ => Real.sinh (y * d) • b))
      ((Real.sinh (t * d) * d) • a + (Real.cosh (t * d) * d) • b) t :=
    h1.add h2
  have hfun : ((fun y : ℝ => Real.cosh (y * d) • a) +
      (fun y : ℝ => Real.sinh (y * d) • b)) =
      (fun tau : ℝ => Real.cosh (tau * d) • a + Real.sinh (tau * d) • b) := by
    funext tau
    rfl
  rw [hfun] at h
  exact h

/-! ## Sphere factor -/

/-- The spherical angle between two ambient vectors, defined as
`arccos (inner z0 z1)`. On unit vectors with inner product greater than `-1`
this lies in `[0, pi)` and equals the geodesic distance. What this proves:
an explicit definition only. What it does not prove: uniqueness of a
logarithm at the antipode or any statement away from the stated domain. -/
def sphereAngle {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arccos (inner ℝ z₀ z₁)

/-- The unit tangent direction at `z0` toward `z1`, obtained by normalising
`z1 - inner z0 z1 • z0`. When `sin (sphereAngle z0 z1) = 0` it is set to
`0`, which covers the coincident case `z0 = z1`; at the antipode this choice
is a convention and is not a logarithm. What this proves: an explicit
definition only. What it does not prove: that the direction is a unit vector
outside the proved cases `-1 < inner z0 z1 < 1`. -/
def sphereW {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : Real.sin (sphereAngle z₀ z₁) = 0 then 0
  else (Real.sin (sphereAngle z₀ z₁))⁻¹ • (z₁ - (inner ℝ z₀ z₁) • z₀)

/-- Explicit ambient geodesic interpolation on the unit sphere:
`z_t = cos (t * theta) • z0 + sin (t * theta) • w`, with `theta` the
spherical angle and `w` the unit tangent direction defined above. What this
proves: an explicit formula only. What it does not prove: that `z_t` is a
unit vector for arbitrary input, or that it is a Riemannian exponential map
in a manifold library sense. -/
def sphereCurve {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  Real.cos (t * sphereAngle z₀ z₁) • z₀ +
    Real.sin (t * sphereAngle z₀ z₁) • sphereW z₀ z₁

/-- Explicit ambient spherical logarithm at `p` pointing toward `q`:
`(arccos (inner p q) / sin (arccos (inner p q))) • (q - inner p q • p)`.
When `sin (sphereAngle p q) = 0` it returns `0`. What this proves: an
explicit formula that agrees with the inverse exponential on the stated
non-antipodal domain. What it does not prove: any value at the antipode,
where the logarithm is not unique and is discontinuous; it also does not
prove that `p` and `q` are unit vectors for arbitrary input. -/
def sphereLog {n : ℕ} (p q : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  if h : Real.sin (sphereAngle p q) = 0 then 0
  else (sphereAngle p q / Real.sin (sphereAngle p q)) • (q - (inner ℝ p q) • p)

/-- On a unit vector, the real inner product with itself is `1`. What this
proves: the norm-to-inner-product identity in the unit case. What it does not
prove: anything about non-unit vectors. -/
lemma inner_self_eq_one_of_norm_eq_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ‖z‖ = 1) : inner ℝ z z = 1 := by
  rw [real_inner_self_eq_norm_sq, hz]
  norm_num

/-- Cauchy-Schwarz bounds for two unit vectors: their inner product lies in
`[-1, 1]`. What this proves: the interval bound only. What it does not
prove: norm conservation of the interpolation or any manifold statement. -/
lemma sphere_inner_bounds {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n))
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) :
    -1 ≤ inner ℝ z₀ z₁ ∧ inner ℝ z₀ z₁ ≤ 1 := by
  have h := abs_real_inner_le_norm z₀ z₁
  rw [hz₀, hz₁, mul_one] at h
  exact abs_le.mp h

/-- The cosine of the spherical angle is the inner product. What this proves:
the defining relation of `sphereAngle` on unit vectors. What it does not
prove: the value of the angle itself or any derivative statement. -/
lemma sphere_cos_angle_eq {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n))
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1) :
    Real.cos (sphereAngle z₀ z₁) = inner ℝ z₀ z₁ := by
  rcases sphere_inner_bounds z₀ z₁ hz₀ hz₁ with ⟨h1, h2⟩
  exact Real.cos_arccos h1 h2

/-- The sine of the spherical angle is `sqrt (1 - inner z0 z1 ^ 2)`. What
this proves: the elementary `arccos` sine identity. What it does not prove:
positivity for arbitrary inputs, which is proved separately under
`-1 < inner z0 z1 < 1`. -/
lemma sphere_sin_angle_eq {n : ℕ} (z₀ z₁ : EuclideanSpace ℝ (Fin n)) :
    Real.sin (sphereAngle z₀ z₁) = Real.sqrt (1 - (inner ℝ z₀ z₁) ^ 2) := by
  unfold sphereAngle
  exact Real.sin_arccos (inner ℝ z₀ z₁)

/-- Under `-1 < inner z0 z1 < 1`, the sine of the spherical angle is
strictly positive, hence nonzero. What this proves: nondegeneracy of the
angle away from coincidence and the antipode. What it does not prove: the
antipodal case, where the sine is zero. -/
lemma sphere_sin_pos {n : ℕ} {z₀ z₁ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (hcut : -1 < inner ℝ z₀ z₁) (hlt : inner ℝ z₀ z₁ < 1) :
    0 < Real.sin (sphereAngle z₀ z₁) := by
  rw [sphere_sin_angle_eq]
  apply Real.sqrt_pos.mpr
  have hmul : 0 < (1 - inner ℝ z₀ z₁) * (1 + inner ℝ z₀ z₁) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hmul]

/-- The tangent direction `sphereW z0 z1` is orthogonal to `z0`. What this
proves: the tangency relation in the nondegenerate case. What it does not
prove: the antipodal or coincident edge cases, nor any derivative. -/
lemma sphereW_inner_z0 {n : ℕ} {z₀ z₁ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (hcut : -1 < inner ℝ z₀ z₁) (hlt : inner ℝ z₀ z₁ < 1) :
    inner ℝ z₀ (sphereW z₀ z₁) = 0 := by
  have hspos := sphere_sin_pos hz₀ hz₁ hcut hlt
  have hsne : Real.sin (sphereAngle z₀ z₁) ≠ 0 := ne_of_gt hspos
  have hzz : inner ℝ z₀ z₀ = 1 := inner_self_eq_one_of_norm_eq_one hz₀
  unfold sphereW
  rw [dif_neg hsne]
  simp only [real_inner_smul_right, inner_sub_right, real_inner_smul_right, hzz]
  have hzero : inner ℝ z₀ z₁ - inner ℝ z₀ z₁ * 1 = 0 := by ring
  rw [hzero, mul_zero]

/-- The tangent direction `sphereW z0 z1` is a unit vector. What this
proves: the normalisation identity in the nondegenerate case. What it does
not prove: the antipodal or coincident edge cases, nor any derivative. -/
lemma sphereW_inner_self {n : ℕ} {z₀ z₁ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (hcut : -1 < inner ℝ z₀ z₁) (hlt : inner ℝ z₀ z₁ < 1) :
    inner ℝ (sphereW z₀ z₁) (sphereW z₀ z₁) = 1 := by
  have hspos := sphere_sin_pos hz₀ hz₁ hcut hlt
  have hsne : Real.sin (sphereAngle z₀ z₁) ≠ 0 := ne_of_gt hspos
  have hzz : inner ℝ z₀ z₀ = 1 := inner_self_eq_one_of_norm_eq_one hz₀
  have hz1z1 : inner ℝ z₁ z₁ = 1 := inner_self_eq_one_of_norm_eq_one hz₁
  have hs_sq : (Real.sin (sphereAngle z₀ z₁)) ^ 2 = 1 - (inner ℝ z₀ z₁) ^ 2 := by
    have h := Real.sin_sq_add_cos_sq (sphereAngle z₀ z₁)
    rw [sphere_cos_angle_eq z₀ z₁ hz₀ hz₁] at h
    linarith
  have hinnerT : inner ℝ (z₁ - (inner ℝ z₀ z₁) • z₀)
      (z₁ - (inner ℝ z₀ z₁) • z₀) = 1 - (inner ℝ z₀ z₁) ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hz1z1, hzz, real_inner_comm z₀ z₁]
    ring
  unfold sphereW
  rw [dif_neg hsne]
  rw [real_inner_smul_left, real_inner_smul_right]
  rw [hinnerT, ← hs_sq]
  field_simp [hsne]

/-- Decomposition of `z1` in the orthonormal pair `(z0, sphereW z0 z1)`:
`z1 = inner z0 z1 • z0 + sin (sphereAngle z0 z1) • sphereW z0 z1`. What
this proves: the explicit planar decomposition in the nondegenerate case.
What it does not prove: any derivative statement. -/
lemma sphereW_decomp {n : ℕ} {z₀ z₁ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (hcut : -1 < inner ℝ z₀ z₁) (hlt : inner ℝ z₀ z₁ < 1) :
    z₁ = (inner ℝ z₀ z₁) • z₀ + Real.sin (sphereAngle z₀ z₁) • sphereW z₀ z₁ := by
  have hspos := sphere_sin_pos hz₀ hz₁ hcut hlt
  have hsne : Real.sin (sphereAngle z₀ z₁) ≠ 0 := ne_of_gt hspos
  unfold sphereW
  rw [dif_neg hsne]
  rw [smul_smul]
  have hcancel : Real.sin (sphereAngle z₀ z₁) *
      (Real.sin (sphereAngle z₀ z₁))⁻¹ = 1 := mul_inv_cancel₀ hsne
  rw [hcancel, one_smul]
  abel

/-- Sphere factor trajectory identity: for unit vectors `z0 z1` with
`-1 < inner z0 z1` (away from the antipodal cut locus) and `t ∈ [0, 1)`,
the explicit ambient interpolation `sphereCurve z0 z1` has derivative
`(1 / (1 - t)) • sphereLog (sphereCurve z0 z1 t) z1`. What this proves: the
ambient derivative identity with the explicit trigonometric formulas. What
it does not prove: any statement through `Mathlib.Geometry.Manifold`, chart
or measure-theoretic equivalence of the flow matching objective; nor the
antipodal case `inner z0 z1 = -1`, where the logarithm is not unique and is
discontinuous at the antipode. -/
theorem sphereCurve_hasDerivAt
    {n : ℕ} {z₀ z₁ : EuclideanSpace ℝ (Fin n)}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (hcut : -1 < inner ℝ z₀ z₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (sphereCurve z₀ z₁)
      ((1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁) t := by
  by_cases hsin : Real.sin (sphereAngle z₀ z₁) = 0
  · -- Coincident case: inner z0 z1 = 1 and the curve is constant.
    have hbounds := sphere_inner_bounds z₀ z₁ hz₀ hz₁
    have hc_le : inner ℝ z₀ z₁ ≤ 1 := hbounds.2
    have hs_eq : Real.sqrt (1 - (inner ℝ z₀ z₁) ^ 2) = 0 := by
      have h := sphere_sin_angle_eq z₀ z₁
      rw [h] at hsin
      exact hsin
    have hnonneg : 0 ≤ 1 - (inner ℝ z₀ z₁) ^ 2 := by
      nlinarith [hbounds.1, hbounds.2]
    have hc0 : 1 - (inner ℝ z₀ z₁) ^ 2 = 0 := (Real.sqrt_eq_zero hnonneg).mp hs_eq
    have hprod : (inner ℝ z₀ z₁ - 1) * (inner ℝ z₀ z₁ + 1) = 0 := by
      nlinarith [hc0]
    have hc1 : inner ℝ z₀ z₁ = 1 := by
      rcases mul_eq_zero.mp hprod with h1 | h1
      · linarith
      · linarith
    have hang : sphereAngle z₀ z₁ = 0 := by
      unfold sphereAngle
      rw [hc1, Real.arccos_one]
    have hcurve : sphereCurve z₀ z₁ = fun _ => z₀ := by
      funext tau
      unfold sphereCurve sphereW
      rw [dif_pos (by rw [hang]; simp)]
      rw [hang]
      simp
    have hderiv : HasDerivAt (sphereCurve z₀ z₁) 0 t := by
      rw [hcurve]
      exact hasDerivAt_const t z₀
    have hlog0 : sphereLog (sphereCurve z₀ z₁ t) z₁ = 0 := by
      have hval : sphereCurve z₀ z₁ t = z₀ := congrFun hcurve t
      rw [hval]
      unfold sphereLog sphereAngle
      rw [hc1, Real.arccos_one]
      simp
    have htarget : (1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁ = 0 := by
      rw [hlog0, smul_zero]
    rw [htarget]
    exact hderiv
  · -- Nondegenerate case: -1 < c < 1.
    have hbounds := sphere_inner_bounds z₀ z₁ hz₀ hz₁
    have hc_lt : inner ℝ z₀ z₁ < 1 := by
      by_contra hnot
      have hceq : inner ℝ z₀ z₁ = 1 := le_antisymm hbounds.2 (not_lt.mp hnot)
      apply hsin
      rw [sphere_sin_angle_eq, hceq]
      norm_num
    have hspos := sphere_sin_pos hz₀ hz₁ hcut hc_lt
    have hsne : Real.sin (sphereAngle z₀ z₁) ≠ 0 := ne_of_gt hspos
    set theta : ℝ := sphereAngle z₀ z₁ with htheta
    set c : ℝ := inner ℝ z₀ z₁ with hc
    set s : ℝ := Real.sin theta with hs
    set w : EuclideanSpace ℝ (Fin n) := sphereW z₀ z₁ with hw
    have hcos_theta : Real.cos theta = c := by
      rw [htheta, hc]
      exact sphere_cos_angle_eq z₀ z₁ hz₀ hz₁
    have hsin_theta : Real.sin theta = s := rfl
    have hw_z0 : inner ℝ z₀ w = 0 := sphereW_inner_z0 hz₀ hz₁ hcut hc_lt
    have hw_self : inner ℝ w w = 1 := sphereW_inner_self hz₀ hz₁ hcut hc_lt
    have hz1_decomp : z₁ = c • z₀ + s • w := by
      rw [hc, hs, hw, htheta]
      exact sphereW_decomp hz₀ hz₁ hcut hc_lt
    have htheta_pos : 0 < theta := by
      rw [htheta]
      exact Real.arccos_pos.mpr hc_lt
    have htheta_lt : theta < Real.pi := by
      rw [htheta]
      exact Real.arccos_lt_pi.mpr hcut
    have hcurve_t : sphereCurve z₀ z₁ t =
        Real.cos (t * theta) • z₀ + Real.sin (t * theta) • w := by
      unfold sphereCurve
      rw [htheta, hw]
    -- Derivative of the curve.
    have hderiv0 : HasDerivAt (sphereCurve z₀ z₁)
        ((-(Real.sin (t * theta) * theta)) • z₀ +
          (Real.cos (t * theta) * theta) • w) t := by
      have h := hasDerivAt_cos_sin_smul z₀ w theta t
      -- Rewrite the curve into the helper's form.
      have hfun : sphereCurve z₀ z₁ =
          (fun tau : ℝ => Real.cos (tau * theta) • z₀ + Real.sin (tau * theta) • w) := by
        funext tau
        unfold sphereCurve
        rw [htheta, hw]
      rw [hfun]
      exact h
    -- Inner product of the curve point with z1.
    have hinner_curve : inner ℝ (sphereCurve z₀ z₁ t) z₁ =
        Real.cos ((1 - t) * theta) := by
      rw [hcurve_t, hz1_decomp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rw [inner_add_right, inner_add_right]
      simp only [real_inner_smul_right, real_inner_smul_right,
        inner_self_eq_one_of_norm_eq_one hz₀, hw_z0, hw_self, real_inner_comm z₀ w]
      have hcos_sub : Real.cos (t * theta) * c +
          Real.sin (t * theta) * s = Real.cos ((1 - t) * theta) := by
        rw [show (1 - t) * theta = theta - t * theta by ring, Real.cos_sub,
          hcos_theta, hsin_theta]
        ring
      rw [← hcos_sub]
      ring
    -- The angle at the curve point is (1 - t) * theta.
    have hangle_curve : sphereAngle (sphereCurve z₀ z₁ t) z₁ = (1 - t) * theta := by
      unfold sphereAngle
      rw [hinner_curve]
      apply Real.arccos_cos
      · exact mul_nonneg (by linarith) (le_of_lt htheta_pos)
      · have hle : (1 - t) * theta ≤ theta := by
          simpa using mul_le_of_le_one_left (le_of_lt htheta_pos) (by linarith : 1 - t ≤ 1)
        exact le_trans hle (le_of_lt htheta_lt)
    have hang_pos : 0 < (1 - t) * theta :=
      mul_pos (by linarith) htheta_pos
    have hang_le : (1 - t) * theta ≤ theta := by
      simpa using mul_le_of_le_one_left (le_of_lt htheta_pos) (by linarith : 1 - t ≤ 1)
    have hang_lt : (1 - t) * theta < Real.pi := lt_of_le_of_lt hang_le htheta_lt
    have hsin_angle_pos := Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
    have hsin_angle_ne : Real.sin (sphereAngle (sphereCurve z₀ z₁ t) z₁) ≠ 0 := by
      rw [hangle_curve]
      exact ne_of_gt hsin_angle_pos
    have hlog_eq : sphereLog (sphereCurve z₀ z₁ t) z₁ =
        (((1 - t) * theta) / Real.sin ((1 - t) * theta)) •
          (z₁ - Real.cos ((1 - t) * theta) • sphereCurve z₀ z₁ t) := by
      unfold sphereLog
      rw [dif_neg hsin_angle_ne, hangle_curve, hinner_curve]
    have htarget_eq :
        (1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁ =
          (theta / Real.sin ((1 - t) * theta)) •
            (z₁ - Real.cos ((1 - t) * theta) • sphereCurve z₀ z₁ t) := by
      rw [hlog_eq, smul_smul]
      have h1t : 1 - t ≠ 0 := by linarith
      congr 1
      field_simp [h1t]
    -- Vector identity for the logarithm direction.
    have hvec : z₁ - Real.cos ((1 - t) * theta) • sphereCurve z₀ z₁ t =
        Real.sin ((1 - t) * theta) •
          ((-Real.sin (t * theta)) • z₀ + Real.cos (t * theta) • w) := by
      have hcos_add : c = Real.cos ((1 - t) * theta) * Real.cos (t * theta) -
          Real.sin ((1 - t) * theta) * Real.sin (t * theta) := by
        have h := Real.cos_add ((1 - t) * theta) (t * theta)
        have hsum : (1 - t) * theta + t * theta = theta := by ring
        rw [hsum, hcos_theta] at h
        exact h
      have hsin_add : s = Real.sin ((1 - t) * theta) * Real.cos (t * theta) +
          Real.cos ((1 - t) * theta) * Real.sin (t * theta) := by
        have h := Real.sin_add ((1 - t) * theta) (t * theta)
        have hsum : (1 - t) * theta + t * theta = theta := by ring
        rw [hsum, hsin_theta] at h
        exact h
      rw [hcurve_t, hz1_decomp]
      simp only [smul_add, smul_smul, smul_neg, neg_smul]
      rw [hcos_add, hsin_add]
      module
    have htarget_eq' :
        (1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁ =
          ((-(Real.sin (t * theta) * theta)) • z₀ +
            (Real.cos (t * theta) * theta) • w) := by
      rw [htarget_eq, hvec]
      have hsin_angle_ne' : Real.sin ((1 - t) * theta) ≠ 0 := ne_of_gt hsin_angle_pos
      rw [smul_smul]
      have hsin_angle_ne'' : Real.sin (theta * (1 - t)) ≠ 0 := by
        rw [mul_comm]
        exact hsin_angle_ne'
      have hcancel : (theta / Real.sin ((1 - t) * theta)) *
          Real.sin ((1 - t) * theta) = theta := by
        field_simp [hsin_angle_ne', hsin_angle_ne'']
      rw [hcancel]
      rw [smul_add]
      have h1 : theta • ((-Real.sin (t * theta)) • z₀) =
          (-(Real.sin (t * theta) * theta)) • z₀ := by
        rw [smul_smul]
        congr 1
        ring
      have h2 : theta • (Real.cos (t * theta) • w) =
          (Real.cos (t * theta) * theta) • w := by
        rw [smul_smul]
        congr 1
        ring
      rw [h1, h2]
    rw [htarget_eq']
    exact hderiv0


/-! ## Hyperboloid factor -/

/-- An ambient point of the Lorentz space `ℝ × ℝⁿ`: time coordinate first,
spatial Euclidean vector second. This is a type abbreviation only. -/
abbrev HyperPoint (n : ℕ) := ℝ × EuclideanSpace ℝ (Fin n)

/-- The Lorentz bilinear form with signature `(-, +, ..., +)` on
`ℝ × ℝⁿ`, namely `-((x.1) * (y.1)) + inner x.2 y.2`. What this proves: an
explicit definition only. What it does not prove: nondegeneracy, any
geodesic completeness statement, or any manifold construction. -/
def lorentzInner {n : ℕ} (x y : HyperPoint n) : ℝ :=
  - x.1 * y.1 + inner ℝ x.2 y.2

/-- Additivity of `lorentzInner` in its second argument. What this proves:
one bilinearity rule. What it does not prove: anything about the hyperboloid
level set. -/
lemma lorentzInner_add_right {n : ℕ} (x y z : HyperPoint n) :
    lorentzInner x (y + z) = lorentzInner x y + lorentzInner x z := by
  simp [lorentzInner, inner_add_right]
  ring

/-- Additivity of `lorentzInner` in its first argument. What this proves:
one bilinearity rule. What it does not prove: anything about the hyperboloid
level set. -/
lemma lorentzInner_add_left {n : ℕ} (x y z : HyperPoint n) :
    lorentzInner (x + y) z = lorentzInner x z + lorentzInner y z := by
  simp [lorentzInner, inner_add_left]
  ring

/-- Real homogeneity of `lorentzInner` in its second argument. What this
proves: one bilinearity rule. What it does not prove: anything about the
hyperboloid level set. -/
lemma lorentzInner_smul_right {n : ℕ} (x y : HyperPoint n) (r : ℝ) :
    lorentzInner x (r • y) = r * lorentzInner x y := by
  simp [lorentzInner, inner_smul_right]
  ring

/-- Real homogeneity of `lorentzInner` in its first argument. What this
proves: one bilinearity rule. What it does not prove: anything about the
hyperboloid level set. -/
lemma lorentzInner_smul_left {n : ℕ} (x y : HyperPoint n) (r : ℝ) :
    lorentzInner (r • x) y = r * lorentzInner x y := by
  simp [lorentzInner, real_inner_smul_left]
  ring

/-- Symmetry of `lorentzInner`. What this proves: symmetry of the ambient
bilinear form. What it does not prove: positivity or any metric statement. -/
lemma lorentzInner_comm {n : ℕ} (x y : HyperPoint n) :
    lorentzInner x y = lorentzInner y x := by
  simp [lorentzInner, real_inner_comm]
  ring

/-- The ambient hyperboloid condition: positive time coordinate and the level
equation `z.1 ^ 2 = inner z.2 z.2 + 1`. What this proves: an explicit
predicate only. What it does not prove: transitivity, completeness, or a
manifold structure. -/
def OnHyperboloid {n : ℕ} (z : HyperPoint n) : Prop :=
  0 < z.1 ∧ z.1 ^ 2 = inner ℝ z.2 z.2 + 1

/-- On the hyperboloid, the Lorentz square of a point is `-1`. What this
proves: the level-set identity for `lorentzInner`. What it does not prove:
any geodesic or manifold statement. -/
lemma lorentzInner_self_of_on {n : ℕ} {z : HyperPoint n}
    (hz : OnHyperboloid z) : lorentzInner z z = -1 := by
  rcases hz with ⟨hpos, hlevel⟩
  unfold lorentzInner
  nlinarith [hlevel]

/-- On the hyperboloid, the squared Euclidean norm of the spatial component
equals `z.1 ^ 2 - 1`. What this proves: the norm form of the level
equation. What it does not prove: any manifold statement. -/
lemma hyper_norm_sq_eq {n : ℕ} {z : HyperPoint n} (hz : OnHyperboloid z) :
    (‖z.2‖) ^ 2 = z.1 ^ 2 - 1 := by
  rw [← real_inner_self_eq_norm_sq]
  linarith [hz.2]

/-- On the hyperboloid, the time coordinate is at least `1`. What this
proves: positivity of time together with the level equation gives
`1 ≤ z.1`. What it does not prove: anything about spatial direction. -/
lemma hyper_time_one_le {n : ℕ} {z : HyperPoint n} (hz : OnHyperboloid z) :
    1 ≤ z.1 := by
  have hpos := hz.1
  have hnsq := hyper_norm_sq_eq hz
  have hnn : 0 ≤ (‖z.2‖) ^ 2 := sq_nonneg _
  have hsq1 : 1 ≤ z.1 ^ 2 := by nlinarith
  have hprod : 0 ≤ (z.1 - 1) * (z.1 + 1) := by nlinarith
  have hposplus : 0 < z.1 + 1 := by linarith
  have hnonneg : 0 ≤ z.1 - 1 := by
    by_contra hneg
    have hneg' : z.1 - 1 < 0 := not_le.mp hneg
    have hlt : (z.1 - 1) * (z.1 + 1) < 0 := mul_neg_of_neg_of_pos hneg' hposplus
    linarith
  linarith

/-- For two points on the hyperboloid, the quantity `-lorentzInner x y` is
at least `1`, so `arcosh` is defined. What this proves: the Hadamard
non-cut-locus inequality from the level equation via Cauchy-Schwarz. What it
does not prove: equality classification or any manifold structure. -/
lemma one_le_neg_lorentzInner {n : ℕ} {x y : HyperPoint n}
    (hx : OnHyperboloid x) (hy : OnHyperboloid y) :
    1 ≤ - lorentzInner x y := by
  set a := x.1
  set b := y.1
  set u := x.2
  set v := y.2
  have ha1 : 1 ≤ a := hyper_time_one_le hx
  have hb1 : 1 ≤ b := hyper_time_one_le hy
  have hu_sq : (‖u‖) ^ 2 = a ^ 2 - 1 := hyper_norm_sq_eq hx
  have hv_sq : (‖v‖) ^ 2 = b ^ 2 - 1 := hyper_norm_sq_eq hy
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg v
  have hinner : inner ℝ u v ≤ ‖u‖ * ‖v‖ := by
    have h := abs_real_inner_le_norm u v
    exact le_trans (le_abs_self _) h
  have hprod_nonneg : 0 ≤ (a * b - 1 - ‖u‖ * ‖v‖) * (a * b - 1 + ‖u‖ * ‖v‖) := by
    have hd : (a * b - 1 - ‖u‖ * ‖v‖) * (a * b - 1 + ‖u‖ * ‖v‖) = (a - b) ^ 2 := by
      calc
        (a * b - 1 - ‖u‖ * ‖v‖) * (a * b - 1 + ‖u‖ * ‖v‖)
            = (a * b - 1) ^ 2 - (‖u‖ * ‖v‖) ^ 2 := by ring
        _ = (a * b - 1) ^ 2 - ((‖u‖) ^ 2 * (‖v‖) ^ 2) := by rw [mul_pow]
        _ = (a - b) ^ 2 := by rw [hu_sq, hv_sq]; ring
    rw [hd]
    exact sq_nonneg _
  have hsum_nonneg : 0 ≤ a * b - 1 + ‖u‖ * ‖v‖ := by
    have hmul : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg hu0 hv0
    nlinarith [ha1, hb1]
  have hprod_le : ‖u‖ * ‖v‖ ≤ a * b - 1 := by
    by_contra hnot
    have hlt' : a * b - 1 < ‖u‖ * ‖v‖ := not_le.mp hnot
    have hneg : a * b - 1 - ‖u‖ * ‖v‖ < 0 := by linarith
    rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
    · have hmul : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg hu0 hv0
      have hab : a * b - 1 = 0 := by nlinarith
      have hpv : ‖u‖ * ‖v‖ = 0 := by nlinarith
      linarith
    · have hlt : (a * b - 1 - ‖u‖ * ‖v‖) * (a * b - 1 + ‖u‖ * ‖v‖) < 0 :=
        mul_neg_of_neg_of_pos hneg hpos
      linarith
  have hlorentz : lorentzInner x y = -a * b + inner ℝ u v := rfl
  nlinarith

/-- The hyperbolic angle `d = arcosh (-lorentzInner z0 z1)`. What this
proves: an explicit definition only. What it does not prove: that the
argument is at least `1` for arbitrary input; that is proved separately for
points on the hyperboloid. -/
def hyperAngle {n : ℕ} (z₀ z₁ : HyperPoint n) : ℝ :=
  Real.arcosh (- lorentzInner z₀ z₁)

/-- The explicit hyperbolic unit tangent direction at `z0` toward `z1`:
`(sinh d)⁻¹ • (z1 + lorentzInner z0 z1 • z0)`. When `sinh d = 0` it is
set to `0`, which covers the coincident case. What this proves: an explicit
definition only. What it does not prove: that the direction is a unit vector
outside the proved positive-angle case. -/
def hyperW {n : ℕ} (z₀ z₁ : HyperPoint n) : HyperPoint n :=
  if h : Real.sinh (hyperAngle z₀ z₁) = 0 then 0
  else (Real.sinh (hyperAngle z₀ z₁))⁻¹ •
    (z₁ + (lorentzInner z₀ z₁) • z₀)

/-- Explicit ambient geodesic interpolation on the Lorentz hyperboloid:
`z_t = cosh (t * d) • z0 + sinh (t * d) • w`. What this proves: an
explicit formula only. What it does not prove: that `z_t` stays on the
hyperboloid for arbitrary input, or that it is a Riemannian exponential map
in a manifold library sense. -/
def hyperCurve {n : ℕ} (z₀ z₁ : HyperPoint n) (t : ℝ) : HyperPoint n :=
  Real.cosh (t * hyperAngle z₀ z₁) • z₀ +
    Real.sinh (t * hyperAngle z₀ z₁) • hyperW z₀ z₁

/-- Explicit ambient hyperbolic logarithm at `p` pointing toward `q`:
`(d / sinh d) • (q + lorentzInner p q • p)`. When `sinh d = 0` it
returns `0`. What this proves: an explicit formula that agrees with the
inverse exponential on the proved domain. What it does not prove: any
manifold-level logarithm statement or measure-theoretic equivalence. -/
def hyperLog {n : ℕ} (p q : HyperPoint n) : HyperPoint n :=
  if h : Real.sinh (hyperAngle p q) = 0 then 0
  else (hyperAngle p q / Real.sinh (hyperAngle p q)) •
    (q + (lorentzInner p q) • p)

/-- On the hyperboloid, the cosine of the hyperbolic angle is
`-lorentzInner z0 z1`. What this proves: the defining relation of
`hyperAngle`. What it does not prove: any derivative statement. -/
lemma hyper_cosh_angle_eq {n : ℕ} {z₀ z₁ : HyperPoint n}
    (hz₀ : OnHyperboloid z₀) (hz₁ : OnHyperboloid z₁) :
    Real.cosh (hyperAngle z₀ z₁) = - lorentzInner z₀ z₁ := by
  unfold hyperAngle
  exact Real.cosh_arcosh (one_le_neg_lorentzInner hz₀ hz₁)

/-- The hyperbolic angle between two hyperboloid points is nonnegative.
What this proves: nonnegativity of `arcosh` on the proved domain. What it
does not prove: strict positivity, which fails for coincident points. -/
lemma hyper_angle_nonneg {n : ℕ} {z₀ z₁ : HyperPoint n}
    (hz₀ : OnHyperboloid z₀) (hz₁ : OnHyperboloid z₁) :
    0 ≤ hyperAngle z₀ z₁ := by
  unfold hyperAngle
  exact Real.arcosh_nonneg (one_le_neg_lorentzInner hz₀ hz₁)

/-- The direction `hyperW z0 z1` is Lorentz-orthogonal to `z0` in the
positive-angle case. What this proves: tangency of the direction. What it
does not prove: the zero-angle edge case or any derivative. -/
lemma hyperW_inner_z0 {n : ℕ} {z₀ z₁ : HyperPoint n}
    (hz₀ : OnHyperboloid z₀) (hz₁ : OnHyperboloid z₁)
    (hdpos : 0 < hyperAngle z₀ z₁) :
    lorentzInner z₀ (hyperW z₀ z₁) = 0 := by
  have hsinh_pos : 0 < Real.sinh (hyperAngle z₀ z₁) :=
    Real.sinh_pos_iff.mpr hdpos
  have hsinh_ne : Real.sinh (hyperAngle z₀ z₁) ≠ 0 := ne_of_gt hsinh_pos
  have hz0self : lorentzInner z₀ z₀ = -1 := lorentzInner_self_of_on hz₀
  unfold hyperW
  rw [dif_neg hsinh_ne]
  rw [lorentzInner_smul_right, lorentzInner_add_right, lorentzInner_smul_right, hz0self]
  ring

/-- The direction `hyperW z0 z1` has Lorentz square `1` in the
positive-angle case. What this proves: the normalisation identity. What it
does not prove: the zero-angle edge case or any derivative. -/
lemma hyperW_inner_self {n : ℕ} {z₀ z₁ : HyperPoint n}
    (hz₀ : OnHyperboloid z₀) (hz₁ : OnHyperboloid z₁)
    (hdpos : 0 < hyperAngle z₀ z₁) :
    lorentzInner (hyperW z₀ z₁) (hyperW z₀ z₁) = 1 := by
  have hsinh_pos : 0 < Real.sinh (hyperAngle z₀ z₁) :=
    Real.sinh_pos_iff.mpr hdpos
  have hsinh_ne : Real.sinh (hyperAngle z₀ z₁) ≠ 0 := ne_of_gt hsinh_pos
  have hz0self : lorentzInner z₀ z₀ = -1 := lorentzInner_self_of_on hz₀
  have hz1self : lorentzInner z₁ z₁ = -1 := lorentzInner_self_of_on hz₁
  have hc_cosh : lorentzInner z₀ z₁ = - Real.cosh (hyperAngle z₀ z₁) := by
    have h := hyper_cosh_angle_eq hz₀ hz₁
    linarith
  have hTT : lorentzInner (z₁ + (lorentzInner z₀ z₁) • z₀)
      (z₁ + (lorentzInner z₀ z₁) • z₀) =
      (lorentzInner z₀ z₁) ^ 2 - 1 := by
    simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
      lorentzInner_smul_right, hz0self, hz1self, lorentzInner_comm z₀ z₁]
    ring
  have hsinh_sq : (Real.sinh (hyperAngle z₀ z₁)) ^ 2 =
      (lorentzInner z₀ z₁) ^ 2 - 1 := by
    have h := Real.cosh_sq_sub_sinh_sq (hyperAngle z₀ z₁)
    have hcosh_eq : Real.cosh (hyperAngle z₀ z₁) = - lorentzInner z₀ z₁ := by
      linarith [hc_cosh]
    rw [hcosh_eq] at h
    nlinarith [h]
  unfold hyperW
  rw [dif_neg hsinh_ne]
  rw [lorentzInner_smul_left, lorentzInner_smul_right]
  rw [hTT, ← hsinh_sq]
  field_simp [hsinh_ne]

/-- Decomposition of `z1` in the Lorentz-orthonormal pair
`(z0, hyperW z0 z1)`:
`z1 = cosh (hyperAngle z0 z1) • z0 + sinh (hyperAngle z0 z1) • hyperW z0 z1`.
What this proves: the explicit two-plane decomposition in the positive-angle
case. What it does not prove: any derivative statement. -/
lemma hyperW_decomp {n : ℕ} {z₀ z₁ : HyperPoint n}
    (hz₀ : OnHyperboloid z₀) (hz₁ : OnHyperboloid z₁)
    (hdpos : 0 < hyperAngle z₀ z₁) :
    z₁ = Real.cosh (hyperAngle z₀ z₁) • z₀ +
      Real.sinh (hyperAngle z₀ z₁) • hyperW z₀ z₁ := by
  have hsinh_pos : 0 < Real.sinh (hyperAngle z₀ z₁) :=
    Real.sinh_pos_iff.mpr hdpos
  have hsinh_ne : Real.sinh (hyperAngle z₀ z₁) ≠ 0 := ne_of_gt hsinh_pos
  have hc_cosh : lorentzInner z₀ z₁ = - Real.cosh (hyperAngle z₀ z₁) := by
    have h := hyper_cosh_angle_eq hz₀ hz₁
    linarith
  unfold hyperW
  rw [dif_neg hsinh_ne]
  rw [smul_smul]
  have hcancel : Real.sinh (hyperAngle z₀ z₁) *
      (Real.sinh (hyperAngle z₀ z₁))⁻¹ = 1 := mul_inv_cancel₀ hsinh_ne
  rw [hcancel, one_smul, hc_cosh, neg_smul]
  abel

/-- Hyperboloid factor trajectory identity: for ambient points `z0 z1` on
the Lorentz hyperboloid and `t ∈ [0, 1)`, the explicit ambient
interpolation `hyperCurve z0 z1` has derivative
`(1 / (1 - t)) • hyperLog (hyperCurve z0 z1 t) z1`. What this proves: the
ambient derivative identity with the explicit `cosh`/`sinh` formulas, with
no cut-locus restriction: the hyperboloid is a Hadamard manifold and the
level-set geometry used in `one_le_neg_lorentzInner` ensures the
`arcosh` argument is at least `1` for every pair of points. What it does not
prove: any statement
through `Mathlib.Geometry.Manifold`, chart or measure-theoretic equivalence
of the flow matching objective; nor geodesic completeness or uniqueness
beyond the explicit formulas. -/
theorem hyperCurve_hasDerivAt
    {n : ℕ} {z₀ z₁ : HyperPoint n}
    (hz₀ : OnHyperboloid z₀) (hz₁ : OnHyperboloid z₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (hyperCurve z₀ z₁)
      ((1 / (1 - t)) • hyperLog (hyperCurve z₀ z₁ t) z₁) t := by
  by_cases hd0 : hyperAngle z₀ z₁ = 0
  · -- Zero-angle case: the curve is constant at z0.
    have hsinh0 : Real.sinh (hyperAngle z₀ z₁) = 0 := by
      rw [hd0]
      simp
    have hcurve : hyperCurve z₀ z₁ = fun _ => z₀ := by
      funext tau
      unfold hyperCurve hyperW
      rw [dif_pos hsinh0, hd0]
      simp
    have hderiv : HasDerivAt (hyperCurve z₀ z₁) 0 t := by
      rw [hcurve]
      exact hasDerivAt_const t z₀
    have hlog0 : hyperLog (hyperCurve z₀ z₁ t) z₁ = 0 := by
      have hval : hyperCurve z₀ z₁ t = z₀ := congrFun hcurve t
      rw [hval]
      unfold hyperLog
      rw [dif_pos hsinh0]
    rw [hlog0, smul_zero]
    exact hderiv
  · -- Positive-angle case.
    have hdpos : 0 < hyperAngle z₀ z₁ :=
      lt_of_le_of_ne (hyper_angle_nonneg hz₀ hz₁) (Ne.symm hd0)
    set d : ℝ := hyperAngle z₀ z₁ with hd
    set w : HyperPoint n := hyperW z₀ z₁ with hw
    set c : ℝ := lorentzInner z₀ z₁ with hc
    have hdpos' : 0 < d := by
      rw [hd]
      exact hdpos
    have hangle_pos : 0 < hyperAngle z₀ z₁ := hdpos
    have hcosh_d : Real.cosh d = -c := by
      rw [hd, hc]
      exact hyper_cosh_angle_eq hz₀ hz₁
    have hc_eq : c = - Real.cosh d := by linarith
    have hw_z0 : lorentzInner z₀ w = 0 := by
      rw [hw]
      exact hyperW_inner_z0 hz₀ hz₁ hangle_pos
    have hw_z0' : lorentzInner w z₀ = 0 := by
      rw [lorentzInner_comm]
      exact hw_z0
    have hw_self : lorentzInner w w = 1 := by
      rw [hw]
      exact hyperW_inner_self hz₀ hz₁ hangle_pos
    have hz1_decomp : z₁ = Real.cosh d • z₀ + Real.sinh d • w := by
      have h := hyperW_decomp hz₀ hz₁ hangle_pos
      rw [← hd, ← hw] at h
      exact h
    have hcurve_t : hyperCurve z₀ z₁ t =
        Real.cosh (t * d) • z₀ + Real.sinh (t * d) • w := by
      unfold hyperCurve
      rw [← hd, ← hw]
    -- Derivative of the curve.
    have hderiv0 : HasDerivAt (hyperCurve z₀ z₁)
        ((Real.sinh (t * d) * d) • z₀ +
          (Real.cosh (t * d) * d) • w) t := by
      have h := hasDerivAt_cosh_sinh_smul z₀ w d t
      have hfun : hyperCurve z₀ z₁ =
          (fun tau : ℝ => Real.cosh (tau * d) • z₀ + Real.sinh (tau * d) • w) := by
        funext tau
        unfold hyperCurve
        rw [← hd, ← hw]
      rw [hfun]
      exact h
    -- Lorentz inner product of the curve point with z1.
    have hinner_curve : lorentzInner (hyperCurve z₀ z₁ t) z₁ =
        - Real.cosh ((1 - t) * d) := by
      rw [hcurve_t, hz1_decomp]
      simp only [lorentzInner_add_left, lorentzInner_add_right, lorentzInner_smul_left,
        lorentzInner_smul_right, lorentzInner_self_of_on hz₀, lorentzInner_self_of_on hz₁,
        hw_z0, hw_z0', hw_self]
      rw [show (1 - t) * d = d - t * d by ring, Real.cosh_sub, hcosh_d, hc_eq]
      ring
    have hangle_curve : hyperAngle (hyperCurve z₀ z₁ t) z₁ = (1 - t) * d := by
      unfold hyperAngle
      rw [hinner_curve, neg_neg]
      exact Real.arcosh_cosh (mul_nonneg (by linarith) (le_of_lt hdpos'))
    have harg_pos : 0 < (1 - t) * d := mul_pos (by linarith) hdpos'
    have hsinh_curve_pos : 0 < Real.sinh ((1 - t) * d) :=
      Real.sinh_pos_iff.mpr harg_pos
    have hsinh_curve_ne : Real.sinh ((1 - t) * d) ≠ 0 := ne_of_gt hsinh_curve_pos
    have hsinh_angle_pos : 0 < Real.sinh (hyperAngle (hyperCurve z₀ z₁ t) z₁) := by
      rw [hangle_curve]
      exact hsinh_curve_pos
    have hsinh_angle_ne : Real.sinh (hyperAngle (hyperCurve z₀ z₁ t) z₁) ≠ 0 :=
      ne_of_gt hsinh_angle_pos
    have hlog_eq : hyperLog (hyperCurve z₀ z₁ t) z₁ =
        (((1 - t) * d) / Real.sinh ((1 - t) * d)) •
          (z₁ - Real.cosh ((1 - t) * d) • hyperCurve z₀ z₁ t) := by
      unfold hyperLog
      rw [dif_neg hsinh_angle_ne, hangle_curve, hinner_curve]
      rw [neg_smul, ← sub_eq_add_neg]
    have htarget_eq :
        (1 / (1 - t)) • hyperLog (hyperCurve z₀ z₁ t) z₁ =
          (d / Real.sinh ((1 - t) * d)) •
            (z₁ - Real.cosh ((1 - t) * d) • hyperCurve z₀ z₁ t) := by
      rw [hlog_eq, smul_smul]
      have h1t : 1 - t ≠ 0 := by linarith
      congr 1
      field_simp [h1t]
    -- Vector identity for the logarithm direction.
    have hvec : z₁ - Real.cosh ((1 - t) * d) • hyperCurve z₀ z₁ t =
        Real.sinh ((1 - t) * d) •
          (Real.sinh (t * d) • z₀ + Real.cosh (t * d) • w) := by
      have hcosh_add : Real.cosh d = Real.cosh ((1 - t) * d) * Real.cosh (t * d) +
          Real.sinh ((1 - t) * d) * Real.sinh (t * d) := by
        have h := Real.cosh_add ((1 - t) * d) (t * d)
        have hsum : (1 - t) * d + t * d = d := by ring
        rw [hsum] at h
        exact h
      have hsinh_add : Real.sinh d = Real.sinh ((1 - t) * d) * Real.cosh (t * d) +
          Real.cosh ((1 - t) * d) * Real.sinh (t * d) := by
        have h := Real.sinh_add ((1 - t) * d) (t * d)
        have hsum : (1 - t) * d + t * d = d := by ring
        rw [hsum] at h
        exact h
      rw [hcurve_t, hz1_decomp]
      simp only [smul_add, smul_smul]
      rw [hcosh_add, hsinh_add]
      module
    have htarget_eq' :
        (1 / (1 - t)) • hyperLog (hyperCurve z₀ z₁ t) z₁ =
          ((Real.sinh (t * d) * d) • z₀ +
            (Real.cosh (t * d) * d) • w) := by
      rw [htarget_eq, hvec]
      rw [smul_smul]
      have hcancel : (d / Real.sinh ((1 - t) * d)) *
          Real.sinh ((1 - t) * d) = d := by
        field_simp [hsinh_curve_ne]
      rw [hcancel]
      rw [smul_add]
      have h1 : d • (Real.sinh (t * d) • z₀) =
          (Real.sinh (t * d) * d) • z₀ := by
        rw [smul_smul]
        rw [show d * Real.sinh (t * d) = Real.sinh (t * d) * d by ring]
      have h2 : d • (Real.cosh (t * d) • w) =
          (Real.cosh (t * d) * d) • w := by
        rw [smul_smul]
        rw [show d * Real.cosh (t * d) = Real.cosh (t * d) * d by ring]
      rw [h1, h2]
    rw [htarget_eq']
    exact hderiv0


/-! ## Rotation factor -/

/-- The `3 × 3` skew-symmetric cross-product matrix of a vector
`u : Fin 3 → ℝ`. What this proves: an explicit matrix definition only.
What it does not prove: that the matrix is skew-symmetric or satisfies any
power identity for arbitrary `u`. -/
def crossMatrix (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -u 2, u 1;
     u 2, 0, -u 0;
     -u 1, u 0, 0]

/-- The cross-product matrix is skew-symmetric. What this proves: the
transpose identity for every `u`. What it does not prove: unit length or
any rotation property. -/
lemma crossMatrix_transpose (u : Fin 3 → ℝ) :
    (crossMatrix u).transpose = - crossMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [crossMatrix]

/-- The square of a cross-product matrix is symmetric. What this proves:
symmetry of `K²` for every `u`. What it does not prove: the unit-vector
cube identity. -/
lemma crossMatrix_sq_transpose (u : Fin 3 → ℝ) :
    ((crossMatrix u) * (crossMatrix u)).transpose =
      (crossMatrix u) * (crossMatrix u) := by
  rw [Matrix.transpose_mul, crossMatrix_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- For a unit vector `u`, the cross-product matrix satisfies `K³ = -K`.
What this proves: the cubic identity from `u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1`.
What it does not prove: any analytic or group statement. -/
lemma crossMatrix_cube (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    crossMatrix u * crossMatrix u * crossMatrix u = - crossMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  all_goals
    first
    | linear_combination (-u 0) * hu
    | linear_combination (-u 1) * hu
    | linear_combination (-u 2) * hu
    | linear_combination (u 0) * hu
    | linear_combination (u 1) * hu
    | linear_combination (u 2) * hu
    | ring

/-- The trace of a cross-product matrix is zero. What this proves: the
trace identity for every `u`. What it does not prove: the trace of its
square. -/
lemma crossMatrix_trace (u : Fin 3 → ℝ) :
    (crossMatrix u).trace = 0 := by
  simp [Matrix.trace_fin_three, crossMatrix]

/-- The trace of the square of a cross-product matrix is
`-2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)`. What this proves: the explicit trace
formula. What it does not prove: the trace of higher powers. -/
lemma crossMatrix_sq_trace (u : Fin 3 → ℝ) :
    ((crossMatrix u) * (crossMatrix u)).trace =
      -2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by
  simp [Matrix.trace_fin_three, crossMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  ring

/-- Abstract product formula for two matrices of the form
`1 + r • K + s • K²` and `1 + p • K + q • K²`, using `K³ = -K` and
`K⁴ = -K²`. What this proves: a purely algebraic expansion in the matrix
ring. What it does not prove: any trigonometric identification of the
coefficients; that is done in the rotation lemmas below. -/
lemma mul_form {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (h3 : K * K * K = -K)
    (h4 : K * K * K * K = -(K * K)) (r s p q : ℝ) :
    (1 + r • K + s • (K * K)) * (1 + p • K + q • (K * K)) =
      1 + (r + p - r * q - s * p) • K +
        (s + q + r * p - s * q) • (K * K) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
  repeat rw [← Matrix.mul_assoc]
  rw [h4, h3]
  simp only [smul_neg]
  module

/-- Abstract product formula for `(1 + r • K + s • K²)` times
`(p • K + q • K²)`, using `K³ = -K` and `K⁴ = -K²`. What this proves: a
purely algebraic expansion in the matrix ring. What it does not prove: any
trigonometric identification of the coefficients. -/
lemma mul_form_lin {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (h3 : K * K * K = -K)
    (h4 : K * K * K * K = -(K * K)) (r s p q : ℝ) :
    (1 + r • K + s • (K * K)) * (p • K + q • (K * K)) =
      (p - r * q - s * p) • K + (q + r * p - s * q) • (K * K) := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_smul]
  repeat rw [← Matrix.mul_assoc]
  rw [h4, h3]
  simp only [smul_neg]
  module

/-- The Rodrigues rotation matrix `1 + sin phi • K + (1 - cos phi) • K²`
formed from the cross-product matrix of `u`. What this proves: an explicit
matrix definition only. What it does not prove: orthogonality, the product
law, or any treatment of `SE(3)`. -/
def rodrigues (u : Fin 3 → ℝ) (phi : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin phi • crossMatrix u +
    (1 - Real.cos phi) • (crossMatrix u * crossMatrix u)

/-- The transpose of a Rodrigues matrix is the Rodrigues matrix at the
negated angle. What this proves: the transpose relation using skew symmetry
of `K` and symmetry of `K²`. What it does not prove: the product law or
that the transpose is an inverse. -/
lemma rodrigues_transpose (u : Fin 3 → ℝ) (phi : ℝ) :
    (rodrigues u phi).transpose = rodrigues u (-phi) := by
  simp [rodrigues, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    crossMatrix_transpose, crossMatrix_sq_transpose, Real.sin_neg, Real.cos_neg]

/-- The Rodrigues product law: for a unit axis `u`,
`rodrigues u a * rodrigues u b = rodrigues u (a + b)`. What this proves: the
one-parameter subgroup law in the explicit `3 × 3` matrix algebra. What it
does not prove: any statement about `SE(3)` screw curves or any manifold
library construction. -/
lemma rodrigues_add (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (a b : ℝ) :
    rodrigues u a * rodrigues u b = rodrigues u (a + b) := by
  have hcube : crossMatrix u * crossMatrix u * crossMatrix u = - crossMatrix u :=
    crossMatrix_cube u hu
  have hfour : crossMatrix u * crossMatrix u * crossMatrix u * crossMatrix u =
      - (crossMatrix u * crossMatrix u) := by
    rw [hcube, Matrix.neg_mul]
  have h := mul_form (K := crossMatrix u) hcube hfour
      (Real.sin a) (1 - Real.cos a) (Real.sin b) (1 - Real.cos b)
  have hcoef1 : Real.sin a + Real.sin b - Real.sin a * (1 - Real.cos b) -
      (1 - Real.cos a) * Real.sin b = Real.sin (a + b) := by
    rw [Real.sin_add]
    ring
  have hcoef2 : (1 - Real.cos a) + (1 - Real.cos b) + Real.sin a * Real.sin b -
      (1 - Real.cos a) * (1 - Real.cos b) = 1 - Real.cos (a + b) := by
    rw [Real.cos_add]
    ring
  unfold rodrigues
  rw [← hcoef1, ← hcoef2]
  exact h

/-- The trace of a Rodrigues matrix is `1 + 2 * cos phi` for a unit axis.
What this proves: the explicit trace formula. What it does not prove: the
symmetric part or any logarithm statement. -/
lemma rodrigues_trace (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (phi : ℝ) :
    (rodrigues u phi).trace = 1 + 2 * Real.cos phi := by
  unfold rodrigues
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul,
    Matrix.trace_smul, crossMatrix_trace, crossMatrix_sq_trace, hu]
  simp
  ring

/-- The skew part of a Rodrigues matrix is `2 * sin phi • K`. What this
proves: `rodrigues u phi - (rodrigues u phi)ᵀ = 2 sin phi • K`. What it
does not prove: the logarithm formula by itself. -/
lemma rodrigues_sub_transpose (u : Fin 3 → ℝ) (phi : ℝ) :
    rodrigues u phi - (rodrigues u phi).transpose =
      (2 * Real.sin phi) • crossMatrix u := by
  rw [rodrigues_transpose]
  unfold rodrigues
  simp only [Real.sin_neg, Real.cos_neg, neg_smul]
  module

/-- A Rodrigues matrix is orthogonal on the left: for a unit axis `u`,
`(rodrigues u phi).transpose * rodrigues u phi = 1`. What this proves:
orthogonality from the product law. What it does not prove: the matrix
inverse notation or any `SE(3)` statement. -/
lemma rodrigues_transpose_mul_self (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (phi : ℝ) :
    (rodrigues u phi).transpose * rodrigues u phi = 1 := by
  rw [rodrigues_transpose, rodrigues_add u hu (-phi) phi]
  have hzero : -phi + phi = 0 := by ring
  rw [hzero]
  simp [rodrigues]

/-- A Rodrigues matrix is orthogonal on the right: for a unit axis `u`,
`rodrigues u phi * (rodrigues u phi).transpose = 1`. What this proves: the
other orthogonality identity. What it does not prove: the matrix inverse
notation or any `SE(3)` statement. -/
lemma rodrigues_mul_transpose_self (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (phi : ℝ) :
    rodrigues u phi * (rodrigues u phi).transpose = 1 := by
  rw [rodrigues_transpose, rodrigues_add u hu phi (-phi)]
  have hzero : phi + -phi = 0 := by ring
  rw [hzero]
  simp [rodrigues]

/-- The matrix inverse of a Rodrigues matrix is its transpose: for a unit
axis `u`, `(rodrigues u phi)⁻¹ = (rodrigues u phi).transpose`. What this
proves: the inverse equals the transpose via left orthogonality. What it does
not prove: any analytic smoothness of the inverse or any `SE(3)` statement. -/
lemma rodrigues_transpose_eq_inv (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (phi : ℝ) :
    (rodrigues u phi)⁻¹ = (rodrigues u phi).transpose :=
  Matrix.inv_eq_left_inv (rodrigues_transpose_mul_self u hu phi)

/-- The body-frame velocity algebra: for a unit axis and every angle,
`(rodrigues u phi)ᵀ * (cos phi • K + sin phi • K²) = K`. What this proves:
the algebraic identity behind the `SO(3)` velocity formula. What it does not
prove: differentiability or any `SE(3)` Cartan-Schouten statement. -/
lemma rodrigues_transpose_mul_lin (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) (phi : ℝ) :
    (rodrigues u phi).transpose *
      (Real.cos phi • crossMatrix u +
        Real.sin phi • (crossMatrix u * crossMatrix u)) = crossMatrix u := by
  have hcube : crossMatrix u * crossMatrix u * crossMatrix u = - crossMatrix u :=
    crossMatrix_cube u hu
  have hfour : crossMatrix u * crossMatrix u * crossMatrix u * crossMatrix u =
      - (crossMatrix u * crossMatrix u) := by
    rw [hcube, Matrix.neg_mul]
  have h := mul_form_lin (K := crossMatrix u) hcube hfour
      (-Real.sin phi) (1 - Real.cos phi) (Real.cos phi) (Real.sin phi)
  have hcoef1 : Real.cos phi - (-Real.sin phi) * Real.sin phi -
      (1 - Real.cos phi) * Real.cos phi = 1 := by
    have hs := Real.sin_sq_add_cos_sq phi
    nlinarith
  have hcoef2 : Real.sin phi + (-Real.sin phi) * Real.cos phi -
      (1 - Real.cos phi) * Real.sin phi = 0 := by ring
  rw [rodrigues_transpose]
  unfold rodrigues
  simp only [Real.sin_neg, Real.cos_neg]
  rw [h, hcoef1, hcoef2]
  simp

/-- The `SO(3)` interpolation curve: `rodrigues u (t * theta)`. What this
proves: an explicit matrix-valued definition only. What it does not prove:
differentiability or the velocity identity; those are proved separately. -/
def so3Curve (u : Fin 3 → ℝ) (theta : ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  rodrigues u (t * theta)

/-- The explicit `SO(3)` matrix velocity:
`(cos (t * theta) * theta) • K + (sin (t * theta) * theta) • K²`. What this
proves: an explicit matrix-valued definition only. What it does not prove:
that it is the derivative; that is proved in `so3Curve_hasDerivAt`. -/
def so3Speed (u : Fin 3 → ℝ) (theta : ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Real.cos (t * theta) * theta) • crossMatrix u +
    (Real.sin (t * theta) * theta) • (crossMatrix u * crossMatrix u)

/-- The explicit `SO(3)` matrix logarithm used here:
`(phi / (2 * sin phi)) • (Q - Qᵀ)` with `phi = arccos ((trace Q - 1) / 2)`,
returning `0` when `sin phi = 0`. What this proves: an explicit formula that
agrees with the inverse rotation exponential for angles in `(0, pi)`. What it
does not prove: the `pi` branch, where `sin phi = 0` and the logarithm is
not unique, or any `SE(3)` logarithm. -/
def so3Log (Q : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let phi := Real.arccos ((Matrix.trace Q - 1) / 2)
  if Real.sin phi = 0 then 0
  else (phi / (2 * Real.sin phi)) • (Q - Q.transpose)

/-- The `so3Log` of the identity matrix is zero. What this proves: the
zero-angle value of the explicit formula. What it does not prove: any
continuity or neighbourhood statement. -/
lemma so3Log_one : so3Log (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  unfold so3Log
  have htrace : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
    simp [Matrix.trace_fin_three]
  rw [htrace]
  norm_num [Real.arccos_one]

/-- Logarithm of a Rodrigues matrix: for a unit axis and rotation angle
`0 < phi < Real.pi`, `so3Log (rodrigues u phi) = phi • crossMatrix u`. What
this proves: the explicit matrix logarithm inverts the Rodrigues curve below
angle `pi`. What it does not prove: the angle `pi` branch or any `SE(3)`
screw curve. -/
lemma so3Log_rodrigues (u : Fin 3 → ℝ)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    {phi : ℝ} (h0 : 0 < phi) (hpi : phi < Real.pi) :
    so3Log (rodrigues u phi) = phi • crossMatrix u := by
  have htr := rodrigues_trace u hu phi
  have hsub := rodrigues_sub_transpose u phi
  have harg : (rodrigues u phi).trace - 1 = 2 * Real.cos phi := by linarith
  have hcosarg : ((rodrigues u phi).trace - 1) / 2 = Real.cos phi := by
    rw [harg]
    ring
  have hang : Real.arccos (((rodrigues u phi).trace - 1) / 2) = phi := by
    rw [hcosarg]
    exact Real.arccos_cos (le_of_lt h0) (le_of_lt hpi)
  have hsin_pos : 0 < Real.sin phi := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hsin_ne : Real.sin phi ≠ 0 := ne_of_gt hsin_pos
  unfold so3Log
  simp only [hang]
  rw [if_neg hsin_ne]
  rw [hsub, smul_smul]
  have hscalar : phi / (2 * Real.sin phi) * (2 * Real.sin phi) = phi := by
    field_simp [hsin_ne]
  rw [hscalar]

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

/-- The `SO(3)` curve has the explicit matrix speed: the derivative of
`so3Curve u theta` at `t` is `so3Speed u theta t`. What this proves: the
ambient matrix derivative with the Rodrigues formula. What it does not prove:
orthogonality or the velocity identity; those are proved separately. -/
lemma so3Curve_hasDerivAt (u : Fin 3 → ℝ) (theta t : ℝ) :
    HasDerivAt (so3Curve u theta) (so3Speed u theta t) t := by
  have harg : HasDerivAt (fun tau : ℝ => tau * theta) theta t := by
    simpa using (hasDerivAt_id t).mul_const theta
  have hsin : HasDerivAt (fun tau : ℝ => Real.sin (tau * theta))
      (Real.cos (t * theta) * theta) t := by
    have h := (Real.hasDerivAt_sin (t * theta)).comp t harg
    simpa [Function.comp_def] using h
  have hcos : HasDerivAt (fun tau : ℝ => Real.cos (tau * theta))
      (-(Real.sin (t * theta) * theta)) t := by
    have h := (Real.hasDerivAt_cos (t * theta)).comp t harg
    simpa [Function.comp_def] using h
  have h1c : HasDerivAt (fun tau : ℝ => 1 - Real.cos (tau * theta))
      (Real.sin (t * theta) * theta) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub hcos
    have hfun : ((fun _ : ℝ => (1 : ℝ)) -
        (fun tau : ℝ => Real.cos (tau * theta))) =
        (fun tau : ℝ => 1 - Real.cos (tau * theta)) := by
      funext tau
      rfl
    rw [hfun] at h
    rw [show 0 - -(Real.sin (t * theta) * theta) = Real.sin (t * theta) * theta by ring] at h
    exact h
  have hK := hsin.smul_const (crossMatrix u)
  have hK2 := h1c.smul_const (crossMatrix u * crossMatrix u)
  have h0 : HasDerivAt (fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 t :=
    hasDerivAt_const t 1
  have hsum := h0.add (hK.add hK2)
  have hfun : ((fun _ : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
      ((fun tau : ℝ => Real.sin (tau * theta) • crossMatrix u) +
        (fun tau : ℝ => (1 - Real.cos (tau * theta)) •
          (crossMatrix u * crossMatrix u)))) = so3Curve u theta := by
    funext tau
    unfold so3Curve rodrigues
    simp [add_assoc]
  rw [hfun] at hsum
  have hderiv_eq : (0 : Matrix (Fin 3) (Fin 3) ℝ) +
      ((Real.cos (t * theta) * theta) • crossMatrix u +
        (Real.sin (t * theta) * theta) • (crossMatrix u * crossMatrix u)) =
      so3Speed u theta t := by
    unfold so3Speed
    rw [zero_add]
  rw [hderiv_eq] at hsum
  exact hsum

/-- Rotation factor velocity identity: for a unit axis `u`, a rotation
angle `0 ≤ theta < Real.pi` and `t ∈ [0, 1)`, the matrix curve
`T_t = so3Curve u theta t` has derivative `so3Speed u theta t`, and its
left-trivialised body velocity satisfies
`T_tᵀ * so3Speed u theta t = (1 / (1 - t)) • so3Log (T_tᵀ * T_1)`.
Because `rodrigues_transpose_mul_self` proves `T_tᵀ * T_t = 1`, the
transpose is the inverse on orthogonal rotations; the statement is written
with the transpose to avoid relying on matrix inverse notation. What this
proves: the ambient `3 × 3` matrix velocity identity for a single-axis
`SO(3)` rotation below angle `pi`. What it does not prove: geodesic
minimality of any `SE(3)` screw curve, the angle `pi` branch, or a
Levi-Civita geodesic interpretation of coupled `SE(3)` motions. Note that
`SE(3)` has no bi-invariant Riemannian metric, so coupled screw curves are
Cartan-Schouten connection curves rather than Levi-Civita geodesics; no
`SE(3)` statement and no geodesic minimality claim is made here. -/
theorem so3Curve_velocity
    {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    {theta t : ℝ} (hθ0 : 0 ≤ theta) (hθpi : theta < Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (so3Curve u theta) (so3Speed u theta t) t ∧
      (so3Curve u theta t).transpose * so3Speed u theta t =
        (1 / (1 - t)) •
          so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1) := by
  have hderiv := so3Curve_hasDerivAt u theta t
  refine ⟨hderiv, ?_⟩
  by_cases hθ : theta = 0
  · subst hθ
    have hcurve : ∀ tau : ℝ, so3Curve u 0 tau = 1 := by
      intro tau
      unfold so3Curve rodrigues
      simp
    have hspeed : so3Speed u 0 t = 0 := by
      unfold so3Speed
      simp
    have hprod : (so3Curve u 0 t).transpose * so3Curve u 0 1 = 1 := by
      rw [hcurve t, hcurve 1]
      simp
    rw [hspeed, hprod, so3Log_one, smul_zero]
    simp
  · have hθpos : 0 < theta := lt_of_le_of_ne hθ0 (Ne.symm hθ)
    have h1t : 1 - t ≠ 0 := by linarith
    have hTt_transpose : (so3Curve u theta t).transpose =
        rodrigues u (-(t * theta)) := by
      unfold so3Curve
      rw [rodrigues_transpose]
    have hprod : (so3Curve u theta t).transpose * so3Curve u theta 1 =
        rodrigues u ((1 - t) * theta) := by
      rw [hTt_transpose]
      unfold so3Curve
      have hone : 1 * theta = theta := by ring
      rw [hone, rodrigues_add u hu (-(t * theta)) theta]
      rw [show -(t * theta) + theta = (1 - t) * theta by ring]
    have hphi0 : 0 < (1 - t) * theta := mul_pos (by linarith) hθpos
    have hphipi : (1 - t) * theta < Real.pi := by
      have hle : (1 - t) * theta ≤ theta := by
        simpa using mul_le_of_le_one_left (le_of_lt hθpos)
          (by linarith : 1 - t ≤ 1)
      exact lt_of_le_of_lt hle hθpi
    have hlog : so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1) =
        ((1 - t) * theta) • crossMatrix u := by
      rw [hprod]
      exact so3Log_rodrigues u hu hphi0 hphipi
    have hrhs :
        (1 / (1 - t)) •
            so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1) =
          theta • crossMatrix u := by
      rw [hlog, smul_smul]
      have hscalar : 1 / (1 - t) * ((1 - t) * theta) = theta := by
        field_simp [h1t]
      rw [hscalar]
    have hspeed : so3Speed u theta t =
        theta • (Real.cos (t * theta) • crossMatrix u +
          Real.sin (t * theta) • (crossMatrix u * crossMatrix u)) := by
      unfold so3Speed
      rw [smul_add, smul_smul, smul_smul]
      rw [mul_comm theta (Real.cos (t * theta)),
        mul_comm theta (Real.sin (t * theta))]
    have htranspose_apply :
        (so3Curve u theta t).transpose *
          (Real.cos (t * theta) • crossMatrix u +
            Real.sin (t * theta) • (crossMatrix u * crossMatrix u)) =
          crossMatrix u := by
      unfold so3Curve
      exact rodrigues_transpose_mul_lin u hu (t * theta)
    have hlhs : (so3Curve u theta t).transpose * so3Speed u theta t =
        theta • crossMatrix u := by
      rw [hspeed, Matrix.mul_smul, htranspose_apply]
    rw [hlhs, hrhs]

/-- The inverse of a curve point is its transpose on the `SO(3)` trajectory.
What this proves: `(so3Curve u theta t)⁻¹ = (so3Curve u theta t)ᵀ` for a
unit axis. What it does not prove: any `SE(3)` statement or the angle `pi`
branch. -/
lemma so3Curve_transpose_eq_inv
    {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    (theta t : ℝ) :
    (so3Curve u theta t)⁻¹ = (so3Curve u theta t).transpose := by
  unfold so3Curve
  exact rodrigues_transpose_eq_inv u hu (t * theta)

/-- Rotation factor velocity identity in the literal inverse notation: for a
unit axis `u`, rotation angle `0 ≤ theta < Real.pi` and `t ∈ [0, 1)`,
the matrix curve `T_t = so3Curve u theta t` has derivative
`so3Speed u theta t` and satisfies
`T_t⁻¹ * so3Speed u theta t = (1 / (1 - t)) • so3Log (T_t⁻¹ * T_1)`.
What this proves: the same statement as `so3Curve_velocity` rewritten using
the proved equality `T_t⁻¹ = T_tᵀ`. What it does not prove: geodesic
minimality of any `SE(3)` screw curve, the angle `pi` branch, or any
Levi-Civita geodesic interpretation of coupled `SE(3)` motions. Note that
`SE(3)` has no bi-invariant Riemannian metric, so coupled screw curves are
Cartan-Schouten connection curves rather than Levi-Civita geodesics; no
`SE(3)` statement and no geodesic minimality claim is made here. -/
theorem so3Curve_velocity_inv
    {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    {theta t : ℝ} (hθ0 : 0 ≤ theta) (hθpi : theta < Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (so3Curve u theta) (so3Speed u theta t) t ∧
      (so3Curve u theta t)⁻¹ * so3Speed u theta t =
        (1 / (1 - t)) •
          so3Log ((so3Curve u theta t)⁻¹ * so3Curve u theta 1) := by
  have hv := so3Curve_velocity hu hθ0 hθpi ht0 ht1
  refine ⟨hv.1, ?_⟩
  rw [so3Curve_transpose_eq_inv hu theta t]
  exact hv.2


/-! ## Product statement -/

set_option synthInstance.maxHeartbeats 200000

/-- The product state: a sphere point, a hyperboloid point and a `3 × 3`
real rotation matrix. What this proves: an explicit type abbreviation only.
What it does not prove: any manifold product construction or metric. -/
abbrev CFMProductState (nS nH : ℕ) :=
  EuclideanSpace ℝ (Fin nS) × (HyperPoint nH × Matrix (Fin 3) (Fin 3) ℝ)

/-- The componentwise product curve formed from the sphere, hyperboloid and
rotation factor curves. What this proves: an explicit definition only. What
it does not prove: differentiability or the product velocity identity; those
are proved separately. -/
def cfmProductCurve {nS nH : ℕ}
    (z₀ z₁ : EuclideanSpace ℝ (Fin nS))
    (w₀ w₁ : HyperPoint nH)
    (u : Fin 3 → ℝ) (theta : ℝ) (t : ℝ) : CFMProductState nS nH :=
  (sphereCurve z₀ z₁ t, (hyperCurve w₀ w₁ t, so3Curve u theta t))

/-- The `SO(3)` ambient speed equals left translation by the rotation matrix
of the scaled body-frame logarithm:
`so3Speed u theta t = T_t * ((1 / (1 - t)) • so3Log (T_tᵀ * T_1))`. What this
proves: the ambient derivative equals the left-translated body velocity using
orthogonality of `T_t`. What it does not prove: any `SE(3)` or manifold
statement, or geodesic minimality of a screw curve. -/
lemma so3Curve_speed_eq_mul_log
    {u : Fin 3 → ℝ} (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    {theta t : ℝ} (hθ0 : 0 ≤ theta) (hθpi : theta < Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    so3Speed u theta t =
      so3Curve u theta t *
        ((1 / (1 - t)) •
          so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1)) := by
  have hv := (so3Curve_velocity hu hθ0 hθpi ht0 ht1).2
  have hmul := congrArg (fun M => so3Curve u theta t * M) hv
  rw [← Matrix.mul_assoc] at hmul
  have horth : so3Curve u theta t * (so3Curve u theta t).transpose = 1 := by
    unfold so3Curve
    exact rodrigues_mul_transpose_self u hu (t * theta)
  rw [horth, Matrix.one_mul] at hmul
  exact hmul

/-- Product statement: on the product of the unit sphere, the Lorentz
hyperboloid and the rotation factor, the componentwise product curve has the
componentwise derivative identity. The first component records
`HasDerivAt` of the product curve with derivative tuple given by the two
ambient logarithms and the left-translated rotation speed; the second
component records that in the left-trivialised tangent coordinates
`(ambient sphere, ambient hyperboloid, T_tᵀ * dT_t / dt)` the product
velocity equals `(1 / (1 - t)) • (log_S, log_H, log_SO3)`. What this
proves: the componentwise product velocity identity assembled from the three
factor theorems. What it does not prove: any measure-theoretic equivalence of
the conditional flow matching objective, any manifold or chart construction,
any `SE(3)` screw-curve statement, or geodesic minimality of the rotation
curve. Note that `SE(3)` has no bi-invariant Riemannian metric, so coupled
screw curves are Cartan-Schouten connection curves rather than Levi-Civita
geodesics; no `SE(3)` statement is made here. -/
theorem cfmProduct_velocity
    {nS nH : ℕ}
    {z₀ z₁ : EuclideanSpace ℝ (Fin nS)}
    {w₀ w₁ : HyperPoint nH}
    {u : Fin 3 → ℝ}
    (hz₀ : ‖z₀‖ = 1) (hz₁ : ‖z₁‖ = 1)
    (hcut : -1 < inner ℝ z₀ z₁)
    (hw₀ : OnHyperboloid w₀) (hw₁ : OnHyperboloid w₁)
    (hu : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1)
    {theta t : ℝ} (hθ0 : 0 ≤ theta) (hθpi : theta < Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt (cfmProductCurve z₀ z₁ w₀ w₁ u theta)
      ((1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁,
        ((1 / (1 - t)) • hyperLog (hyperCurve w₀ w₁ t) w₁,
          so3Curve u theta t *
            ((1 / (1 - t)) •
              so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1)))) t ∧
    ((1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁,
      ((1 / (1 - t)) • hyperLog (hyperCurve w₀ w₁ t) w₁,
        (so3Curve u theta t).transpose *
          (so3Curve u theta t *
            ((1 / (1 - t)) •
              so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1))))) =
      (1 / (1 - t)) •
        (sphereLog (sphereCurve z₀ z₁ t) z₁,
          (hyperLog (hyperCurve w₀ w₁ t) w₁,
            so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1))) := by
  have hS := sphereCurve_hasDerivAt hz₀ hz₁ hcut ht0 ht1
  have hH := hyperCurve_hasDerivAt hw₀ hw₁ ht0 ht1
  have hR0 := (so3Curve_velocity hu hθ0 hθpi ht0 ht1).1
  have hspeed_eq := so3Curve_speed_eq_mul_log hu hθ0 hθpi ht0 ht1
  have hR := hR0.congr_deriv hspeed_eq
  have hinner : HasDerivAt
      (fun tau : ℝ => (hyperCurve w₀ w₁ tau, so3Curve u theta tau))
      ((1 / (1 - t)) • hyperLog (hyperCurve w₀ w₁ t) w₁,
        so3Curve u theta t *
          ((1 / (1 - t)) •
            so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1))) t :=
    hH.prodMk hR
  have hprod : HasDerivAt
      (fun tau : ℝ =>
        (sphereCurve z₀ z₁ tau,
          (hyperCurve w₀ w₁ tau, so3Curve u theta tau)))
      ((1 / (1 - t)) • sphereLog (sphereCurve z₀ z₁ t) z₁,
        ((1 / (1 - t)) • hyperLog (hyperCurve w₀ w₁ t) w₁,
          so3Curve u theta t *
            ((1 / (1 - t)) •
              so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1)))) t :=
    hS.prodMk hinner
  refine ⟨hprod, ?_⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change (so3Curve u theta t).transpose *
          (so3Curve u theta t *
            ((1 / (1 - t)) •
              so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1))) =
          (1 / (1 - t)) •
            so3Log ((so3Curve u theta t).transpose * so3Curve u theta 1)
      rw [← Matrix.mul_assoc]
      have horth : (so3Curve u theta t).transpose * so3Curve u theta t = 1 := by
        unfold so3Curve
        exact rodrigues_transpose_mul_self u hu (t * theta)
      rw [horth, Matrix.one_mul]

end RiemannWorldCFM
