import Mathlib

/-!
# Riemann-World — three-dimensional radial contraction

Author of record: Kin Cheong Yim, Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This self-contained module formalises the radial contraction of `ℝ³` used by
Riemann-World™ and checks the corrected outer-branch Jacobian.  It imports
`Mathlib` only and is independent of `RiemannWorldMathlib`.

Every theorem below carries a doc comment stating what it proves and what it
does not prove.
-/

noncomputable section

open Filter Topology Set Metric
open scoped ContDiff

namespace RiemannWorldRadial3D

/-- The three-dimensional Euclidean space used throughout this module. -/
abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- Radial scalar multiplier of the contraction.  Inside the chart ball
(`r ≤ r0`) it is the constant `1 / r0`; outside (`r > r0`) it is
`2 / r - r0 / r ^ 2 = phi r0 r / r`.  It avoids division by `‖x‖`. -/
def σ (r0 r : ℝ) : ℝ := if r ≤ r0 then 1 / r0 else 2 / r - r0 / r ^ 2

/-- Radial scalar multiplier of the inverse contraction.  For `s ≤ 1` it is
`r0`; for `s > 1` it is `r0 / (s * (2 - s))`.  It avoids division by `‖y‖`. -/
def τ (r0 s : ℝ) : ℝ := if s ≤ 1 then r0 else r0 / (s * (2 - s))

/-- The radial contraction `x ↦ σ r0 ‖x‖ • x`.  It is the same map as
`x ↦ phi r0 ‖x‖ • (x / ‖x‖)` away from the origin, but is defined at the
origin without division. -/
def radial (r0 : ℝ) (x : R3) : R3 := σ r0 ‖x‖ • x

/-- The inverse radial map `y ↦ τ r0 ‖y‖ • y`, defined on `ℝ³` (it is a
left and right inverse on the stated domains). -/
def radialInv (r0 : ℝ) (y : R3) : R3 := τ r0 ‖y‖ • y

/-- Derivative of the scalar multiplier `σ r0`: `0` for `r ≤ r0` and
`2 * r0 / r ^ 3 - 2 / r ^ 2 = 2 * (r0 - r) / r ^ 3` for `r > r0`. -/
def σDeriv (r0 r : ℝ) : ℝ := if r ≤ r0 then 0 else 2 * (r0 - r) / r ^ 3

/-- Derivative of the scalar multiplier `τ r0`: `0` for `s ≤ 1` and
`2 * r0 * (s - 1) / (s * (2 - s)) ^ 2` for `s > 1`. -/
def τDeriv (r0 s : ℝ) : ℝ :=
  if s ≤ 1 then 0 else 2 * r0 * (s - 1) / (s * (2 - s)) ^ 2

/-- The scalar profile `phi r0 r`, the radial distance scale of the
contraction: `r / r0` for `r ≤ r0` and `2 - r0 / r` for `r > r0`. -/
def phi (r0 r : ℝ) : ℝ := if r ≤ r0 then r / r0 else 2 - r0 / r

/-- Derivative of the scalar profile: `1 / r0` for `r ≤ r0` and
`r0 / r ^ 2` for `r > r0`.  At the seam both expressions equal `1 / r0`. -/
def phiDeriv (r0 r : ℝ) : ℝ := if r ≤ r0 then 1 / r0 else r0 / r ^ 2

/-- Derivative of `σ r0` for `r0 > 0` at every real `r`, including the seam
`r = r0` (derivative `0`) and `r = 0` (derivative `0`).  It proves only this
one-variable derivative; it does not prove `C²` regularity or claims at `r0 ≤ 0`. -/
lemma hasDerivAt_sigma (r0 : ℝ) (hr0 : 0 < r0) (r : ℝ) :
    HasDerivAt (σ r0) (σDeriv r0 r) r := by
  rcases lt_trichotomy r r0 with hlt | heq | hgt
  · have hev : σ r0 =ᶠ[𝓝 r] fun _ => 1 / r0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      have ht' : t < r0 := ht
      simp [σ, le_of_lt ht']
    have hc : HasDerivAt (fun _ : ℝ => 1 / r0) (0 : ℝ) r :=
      hasDerivAt_const (x := r) (c := 1 / r0)
    have h := hc.congr_of_eventuallyEq hev
    simpa [σDeriv, le_of_lt hlt] using h
  · subst r
    have hleft : slope (σ r0) r0 =ᶠ[𝓝[<] r0] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyr : y < r0 := hy
      have hσy : σ r0 y = 1 / r0 := by simp [σ, le_of_lt hyr]
      have hσx : σ r0 r0 = 1 / r0 := by simp [σ]
      rw [slope_def_field, hσy, hσx]
      ring
    have hright : slope (σ r0) r0 =ᶠ[𝓝[>] r0]
        fun y => -(y - r0) / (r0 * y ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyr : r0 < y := hy
      have hypos : 0 < y := lt_trans hr0 hyr
      have hσy : σ r0 y = 2 / y - r0 / y ^ 2 := by
        simp [σ, not_le.mpr hyr]
      have hσx : σ r0 r0 = 1 / r0 := by simp [σ]
      rw [slope_def_field, hσy, hσx]
      field_simp [hr0.ne', hypos.ne']
      ring
    have hsub0 : ContinuousAt (fun y : ℝ => y - r0) r0 :=
      (continuousAt_id : ContinuousAt (fun y : ℝ => y) r0).sub
        (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) r0)
    have hnum0 : ContinuousAt (fun y : ℝ => -(y - r0)) r0 := hsub0.neg
    have hden0 : ContinuousAt (fun y : ℝ => r0 * y ^ 2) r0 :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) r0).mul
        ((continuousAt_id : ContinuousAt (fun y : ℝ => y) r0).pow 2)
    have hcont : ContinuousAt (fun y : ℝ => -(y - r0) / (r0 * y ^ 2)) r0 :=
      hnum0.div hden0 (by positivity)
    have hlimR : Tendsto (fun y : ℝ => -(y - r0) / (r0 * y ^ 2))
        (𝓝[>] r0) (𝓝 0) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] r0 ≤ 𝓝 r0)
      have hval : -(r0 - r0) / (r0 * r0 ^ 2) = 0 := by ring
      simpa [hval] using h
    have hleft' : Tendsto (slope (σ r0) r0) (𝓝[<] r0) (𝓝 0) :=
      tendsto_const_nhds.congr' hleft.symm
    have hright' : Tendsto (slope (σ r0) r0) (𝓝[>] r0) (𝓝 0) :=
      hlimR.congr' hright.symm
    have hd := hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft', hright'⟩
    simpa [σDeriv]
  · have hev : σ r0 =ᶠ[𝓝 r] fun t : ℝ => 2 / t - r0 / t ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      have htgt : r0 < t := ht
      simp [σ, not_le.mpr htgt]
    have hrpos : 0 < r := lt_trans hr0 hgt
    have hdiv1 : HasDerivAt (fun t : ℝ => 2 / t) (-(2 : ℝ) / r ^ 2) r := by
      have h := (hasDerivAt_const (x := r) (c := (2 : ℝ))).div (hasDerivAt_id r) hrpos.ne'
      simpa [Pi.div_def] using h
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r ^ (2 - 1) * 1) r :=
      (hasDerivAt_id r).pow 2
    have hdiv2 : HasDerivAt (fun t : ℝ => r0 / t ^ 2)
        (-(r0 * (2 * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2) r := by
      have h := (hasDerivAt_const (x := r) (c := r0)).div hp (pow_ne_zero 2 hrpos.ne')
      simpa [Pi.div_def] using h
    have hsub := hdiv1.sub hdiv2
    have hderiv' : -(2 : ℝ) / r ^ 2 - (-(r0 * (2 * r ^ (2 - 1) * 1)) / (r ^ 2) ^ 2)
        = 2 * (r0 - r) / r ^ 3 := by
      field_simp [hrpos.ne']
      ring
    have h : HasDerivAt (fun t : ℝ => 2 / t - r0 / t ^ 2) (σDeriv r0 r) r := by
      have hval : σDeriv r0 r = 2 * (r0 - r) / r ^ 3 := by
        simp [σDeriv, not_le.mpr hgt]
      rw [hval, ← hderiv']
      simpa [Pi.sub_def] using hsub
    exact h.congr_of_eventuallyEq hev

/-- Continuity of the derivative of `σ r0` on all of `ℝ` for `r0 > 0`.
This is what upgrades `σ r0` from differentiable to `C¹`.  It does not prove
differentiability of `σDeriv r0` or any statement for `r0 ≤ 0`. -/
lemma continuous_sigmaDeriv (r0 : ℝ) (hr0 : 0 < r0) :
    Continuous (σDeriv r0) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r r0 with hlt | heq | hgt
  · have hev : σDeriv r0 =ᶠ[𝓝 r] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      have ht' : t < r0 := ht
      simp [σDeriv, le_of_lt ht']
    exact (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hev
  · subst r
    rw [continuousAt_iff_continuous_left_right]
    constructor
    · have heq : EqOn (σDeriv r0) (fun _ : ℝ => (0 : ℝ)) (Iic r0) := by
        intro y hy
        have hy' : y ≤ r0 := hy
        simp [σDeriv, hy']
      exact (continuousWithinAt_const).congr heq (by simp [σDeriv])
    · have hcontRat : ContinuousAt (fun y : ℝ => 2 * (r0 - y) / y ^ 3) r0 := by
        have hsubR : ContinuousAt (fun y : ℝ => r0 - y) r0 :=
          (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) r0).sub
            (continuousAt_id : ContinuousAt (fun y : ℝ => y) r0)
        have hnum : ContinuousAt (fun y : ℝ => 2 * (r0 - y)) r0 :=
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) r0).mul hsubR
        have hden : ContinuousAt (fun y : ℝ => y ^ 3) r0 :=
          (continuousAt_id : ContinuousAt (fun y : ℝ => y) r0).pow 3
        exact hnum.div hden (pow_ne_zero 3 hr0.ne')
      have heq : EqOn (σDeriv r0) (fun y : ℝ => 2 * (r0 - y) / y ^ 3)
          (Ici r0) := by
        intro y hy
        have hy' : r0 ≤ y := hy
        by_cases hyeq : y = r0
        · subst y; simp [σDeriv]
        · have hlt' : r0 < y := lt_of_le_of_ne hy' (Ne.symm hyeq)
          simp [σDeriv, not_le.mpr hlt']
      exact (hcontRat.continuousWithinAt).congr heq (by simp [σDeriv])
  · have hev : σDeriv r0 =ᶠ[𝓝 r] fun y : ℝ => 2 * (r0 - y) / y ^ 3 := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
      have hlt : r0 < t := ht
      simp [σDeriv, not_le.mpr hlt]
    have hcontRat : ContinuousAt (fun y : ℝ => 2 * (r0 - y) / y ^ 3) r := by
      have hsubR : ContinuousAt (fun y : ℝ => r0 - y) r :=
        (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) r).sub
          (continuousAt_id : ContinuousAt (fun y : ℝ => y) r)
      have hnum : ContinuousAt (fun y : ℝ => 2 * (r0 - y)) r :=
        (continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) r).mul hsubR
      have hden : ContinuousAt (fun y : ℝ => y ^ 3) r :=
        (continuousAt_id : ContinuousAt (fun y : ℝ => y) r).pow 3
      exact hnum.div hden (pow_ne_zero 3 (lt_trans hr0 hgt).ne')
    exact hcontRat.congr_of_eventuallyEq hev

/-- `σ r0` is `C¹` on all of `ℝ` for `r0 > 0`.  It does not prove `C²`
regularity at the seam `r = r0` or any statement for `r0 ≤ 0`. -/
lemma contDiff_sigma (r0 : ℝ) (hr0 : 0 < r0) : ContDiff ℝ 1 (σ r0) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨?_, ?_⟩
  · intro r
    exact (hasDerivAt_sigma r0 hr0 r).differentiableAt
  · have hderiv : deriv (σ r0) = σDeriv r0 := by
      funext r
      exact (hasDerivAt_sigma r0 hr0 r).deriv
    rw [hderiv]
    exact continuous_sigmaDeriv r0 hr0

/-- Continuity of the rational expression used as the outer derivative of
`τ r0` for `1 ≤ s < 2`.  It does not prove continuity at `s = 2` or on the
outer derivative formula for `s ≥ 2`. -/
lemma continuousAt_tauDeriv_rat (r0 : ℝ) {s : ℝ} (hs1 : 1 ≤ s) (hs2 : s < 2) :
    ContinuousAt (fun y : ℝ => 2 * r0 * (y - 1) / (y * (2 - y)) ^ 2) s := by
  have hspos : 0 < s := by linarith
  have h2s : 2 - s ≠ 0 := by linarith
  have hden : (s * (2 - s)) ^ 2 ≠ 0 := by
    have hne : s * (2 - s) ≠ 0 := mul_ne_zero hspos.ne' h2s
    exact pow_ne_zero 2 hne
  have hsub1 : ContinuousAt (fun y : ℝ => y - 1) s :=
    (continuousAt_id : ContinuousAt (fun y : ℝ => y) s).sub
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) s)
  have hnum : ContinuousAt (fun y : ℝ => 2 * r0 * (y - 1)) s :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => 2 * r0) s).mul hsub1
  have hsub2 : ContinuousAt (fun y : ℝ => 2 - y) s :=
    (continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) s).sub
      (continuousAt_id : ContinuousAt (fun y : ℝ => y) s)
  have hprod : ContinuousAt (fun y : ℝ => y * (2 - y)) s :=
    (continuousAt_id : ContinuousAt (fun y : ℝ => y) s).mul hsub2
  have hdenC : ContinuousAt (fun y : ℝ => (y * (2 - y)) ^ 2) s := hprod.pow 2
  exact hnum.div hdenC hden

/-- Derivative of the scalar inverse multiplier `τ r0` at every `s < 2`.
It does not prove any derivative statement at or beyond `s = 2`. -/
lemma hasDerivAt_tau (r0 : ℝ) (hr0 : 0 < r0) {s : ℝ} (hs : s < 2) :
    HasDerivAt (τ r0) (τDeriv r0 s) s := by
  rcases lt_trichotomy s 1 with hlt | heq | hgt
  · have hev : τ r0 =ᶠ[𝓝 s] fun _ => r0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      have htt : t < 1 := ht
      simp [τ, le_of_lt htt]
    have hc : HasDerivAt (fun _ : ℝ => r0) (0 : ℝ) s :=
      hasDerivAt_const (x := s) (c := r0)
    have h := hc.congr_of_eventuallyEq hev
    simpa [τDeriv, le_of_lt hlt] using h
  · subst s
    have hleft : slope (τ r0) 1 =ᶠ[𝓝[<] 1] fun _ => (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyr : y < 1 := hy
      have hτy : τ r0 y = r0 := by simp [τ, le_of_lt hyr]
      have hτx : τ r0 1 = r0 := by simp [τ]
      rw [slope_def_field, hτy, hτx]
      ring
    have hright : slope (τ r0) 1 =ᶠ[𝓝[>] 1]
        fun y => r0 * (y - 1) / (y * (2 - y)) := by
      have hIio : Iio (2 : ℝ) ∈ 𝓝[>] (1 : ℝ) :=
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (mem_Iio.mpr (by norm_num : (1 : ℝ) < 2)))
      filter_upwards [self_mem_nhdsWithin, hIio] with y hy hy2
      have hy1 : 1 < y := hy
      have hy2' : y < 2 := hy2
      have hYpos : 0 < y := lt_trans zero_lt_one hy1
      have h2y : 2 - y ≠ 0 := by linarith
      have hτy : τ r0 y = r0 / (y * (2 - y)) := by
        simp [τ, not_le.mpr hy1]
      have hτx : τ r0 1 = r0 := by simp [τ]
      rw [slope_def_field, hτy, hτx]
      field_simp [hYpos.ne', h2y]
      ring
    have hnum1 : ContinuousAt (fun y : ℝ => r0 * (y - 1)) 1 :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) 1).mul
        ((continuousAt_id : ContinuousAt (fun y : ℝ => y) 1).sub
          (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 1))
    have hden1 : ContinuousAt (fun y : ℝ => y * (2 - y)) 1 :=
      (continuousAt_id : ContinuousAt (fun y : ℝ => y) 1).mul
        ((continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) 1).sub
          (continuousAt_id : ContinuousAt (fun y : ℝ => y) 1))
    have hcont : ContinuousAt (fun y : ℝ => r0 * (y - 1) / (y * (2 - y))) 1 :=
      hnum1.div hden1 (by norm_num)
    have hlimR : Tendsto (fun y : ℝ => r0 * (y - 1) / (y * (2 - y)))
        (𝓝[>] 1) (𝓝 0) := by
      have hcw : ContinuousWithinAt (fun y : ℝ => r0 * (y - 1) / (y * (2 - y)))
          (Ioi 1) 1 := hcont.continuousWithinAt.mono (subset_univ _)
      have hval : r0 * (1 - 1) / (1 * (2 - 1)) = 0 := by ring
      have htend := hcw.tendsto
      simpa [hval] using htend
    have hleft' : Tendsto (slope (τ r0) 1) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' hleft.symm
    have hright' : Tendsto (slope (τ r0) 1) (𝓝[>] 1) (𝓝 0) :=
      hlimR.congr' hright.symm
    have hd := hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft', hright'⟩
    simpa [τDeriv]
  · have hspos : 0 < s := lt_trans zero_lt_one hgt
    have h2s : 2 - s ≠ 0 := by linarith
    have hden : s * (2 - s) ≠ 0 := mul_ne_zero hspos.ne' h2s
    have hev : τ r0 =ᶠ[𝓝 s] fun t : ℝ => r0 / (t * (2 - t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
      have htt : 1 < t := ht
      simp [τ, not_le.mpr htt]
    have hsub1 : HasDerivAt (fun t : ℝ => 2 - t) (-1) s := by
      have h := (hasDerivAt_const (x := s) (c := (2 : ℝ))).sub (hasDerivAt_id' s)
      simpa [Pi.sub_def] using h
    have hd : HasDerivAt (fun t : ℝ => t * (2 - t)) (2 - 2 * s) s := by
      have h := (hasDerivAt_id' s).mul hsub1
      convert h using 1
      ring
    have hq : HasDerivAt (fun t : ℝ => r0 / (t * (2 - t)))
        ((0 * (s * (2 - s)) - r0 * (2 - 2 * s)) / (s * (2 - s)) ^ 2) s :=
      by
        have h := (hasDerivAt_const (x := s) (c := r0)).div hd hden
        simpa [Pi.div_def] using h
    have hval : (0 * (s * (2 - s)) - r0 * (2 - 2 * s)) / (s * (2 - s)) ^ 2
        = τDeriv r0 s := by
      have hτd : τDeriv r0 s = 2 * r0 * (s - 1) / (s * (2 - s)) ^ 2 := by
        simp [τDeriv, not_le.mpr hgt]
      rw [hτd]
      field_simp [hden]
      ring
    have hq' : HasDerivAt (fun t : ℝ => r0 / (t * (2 - t))) (τDeriv r0 s) s := by
      rw [← hval]
      exact hq
    exact hq'.congr_of_eventuallyEq hev

/-- Continuity of `τDeriv r0` on `(-∞, 2)` for `r0 > 0`.  It does not prove
continuity at or beyond `s = 2`. -/
lemma continuousOn_tauDeriv (r0 : ℝ) (hr0 : 0 < r0) :
    ContinuousOn (τDeriv r0) (Iio 2) := by
  intro s hs
  have hs2 : s < 2 := hs
  rcases lt_trichotomy s 1 with hlt | heq | hgt
  · have hev : τDeriv r0 =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      have htt : t < 1 := ht
      simp [τDeriv, le_of_lt htt]
    have hcont : ContinuousAt (τDeriv r0) s :=
      (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq hev
    exact hcont.continuousWithinAt
  · subst s
    have hcont1 : ContinuousAt (τDeriv r0) 1 := by
      rw [continuousAt_iff_continuous_left_right]
      constructor
      · have heq : EqOn (τDeriv r0) (fun _ : ℝ => (0 : ℝ)) (Iic 1) := by
          intro y hy
          have hy' : y ≤ 1 := hy
          simp [τDeriv, hy']
        exact (continuousWithinAt_const).congr heq (by simp [τDeriv])
      · have hcontRat : ContinuousAt
            (fun y : ℝ => 2 * r0 * (y - 1) / (y * (2 - y)) ^ 2) 1 :=
          continuousAt_tauDeriv_rat r0 (le_refl 1) (by norm_num)
        have heq : EqOn (τDeriv r0)
            (fun y : ℝ => 2 * r0 * (y - 1) / (y * (2 - y)) ^ 2) (Ici 1) := by
          intro y hy
          have hy' : 1 ≤ y := hy
          by_cases hyeq : y = 1
          · subst y; simp [τDeriv]
          · have hlt' : 1 < y := lt_of_le_of_ne hy' (Ne.symm hyeq)
            simp [τDeriv, not_le.mpr hlt']
        exact (hcontRat.continuousWithinAt).congr heq (by simp [τDeriv])
    exact hcont1.continuousWithinAt
  · have hev : τDeriv r0 =ᶠ[𝓝 s]
        fun y : ℝ => 2 * r0 * (y - 1) / (y * (2 - y)) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
      have htt : 1 < t := ht
      simp [τDeriv, not_le.mpr htt]
    have hcontRat : ContinuousAt
        (fun y : ℝ => 2 * r0 * (y - 1) / (y * (2 - y)) ^ 2) s :=
      continuousAt_tauDeriv_rat r0 (le_of_lt hgt) hs2
    exact (hcontRat.congr_of_eventuallyEq hev).continuousWithinAt

/-- `τ r0` is `C¹` on `(-∞, 2)` for `r0 > 0`.  It does not prove regularity at
or beyond `s = 2` nor anywhere on the complement of `(-∞, 2)`. -/
lemma contDiffOn_tau (r0 : ℝ) (hr0 : 0 < r0) :
    ContDiffOn ℝ 1 (τ r0) (Iio 2) := by
  rw [contDiffOn_one_iff_derivWithin (isOpen_Iio.uniqueDiffOn)]
  refine ⟨?_, ?_⟩
  · intro s hs
    exact (hasDerivAt_tau r0 hr0 hs).differentiableAt.differentiableWithinAt
  · have heq : EqOn (derivWithin (τ r0) (Iio 2)) (τDeriv r0) (Iio 2) := by
      intro s hs
      have hderiv : deriv (τ r0) s = τDeriv r0 s := (hasDerivAt_tau r0 hr0 hs).deriv
      rw [derivWithin_of_isOpen isOpen_Iio hs, hderiv]
    exact (continuousOn_tauDeriv r0 hr0).congr heq

/-- Positivity of the contraction multiplier `σ r0` on nonnegative radii.
It does not prove any lower bound away from `r = 0` or any statement for
negative radii. -/
lemma sigma_pos (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : 0 ≤ r) : 0 < σ r0 r := by
  unfold σ
  by_cases h : r ≤ r0
  · rw [if_pos h]
    exact one_div_pos.mpr hr0
  · have hlt : r0 < r := lt_of_not_ge h
    have hrpos : 0 < r := lt_trans hr0 hlt
    have hrew : 2 / r - r0 / r ^ 2 = (2 * r - r0) / r ^ 2 := by
      field_simp [hrpos.ne']
    rw [if_neg h, hrew]
    have hnum : 0 < 2 * r - r0 := by nlinarith
    exact div_pos hnum (pow_pos hrpos 2)

/-- Positivity of the inverse multiplier `τ r0` on `(-∞, 2)`.  It does not
prove any lower bound as `s → 2` or any statement for `s ≥ 2`. -/
lemma tau_pos (r0 : ℝ) (hr0 : 0 < r0) {s : ℝ} (hs2 : s < 2) : 0 < τ r0 s := by
  unfold τ
  by_cases h : s ≤ 1
  · rw [if_pos h]
    exact hr0
  · have h1 : 1 < s := lt_of_not_ge h
    have hspos : 0 < s := lt_trans zero_lt_one h1
    rw [if_neg h]
    have h2s : 0 < 2 - s := by linarith
    exact div_pos hr0 (mul_pos hspos h2s)

/-- Norm identity of the contraction: `‖radial r0 x‖ = σ r0 ‖x‖ * ‖x‖`.
It does not by itself prove differentiability, injectivity, or surjectivity. -/
lemma norm_radial (r0 : ℝ) (hr0 : 0 < r0) (x : R3) :
    ‖radial r0 x‖ = σ r0 ‖x‖ * ‖x‖ := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (sigma_pos r0 hr0 (norm_nonneg x))]

/-- The scalar multiplier times the radius recovers the scalar profile:
`σ r0 r * r = phi r0 r` for `r ≥ 0`.  It does not prove the identity for
negative radii. -/
lemma sigma_mul_eq_phi (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : 0 ≤ r) :
    σ r0 r * r = phi r0 r := by
  unfold σ phi
  by_cases h : r ≤ r0
  · rw [if_pos h, if_pos h]
    field_simp [hr0.ne']
  · have hlt : r0 < r := lt_of_not_ge h
    have hrpos : 0 < r := lt_trans hr0 hlt
    rw [if_neg h, if_neg h]
    field_simp [hrpos.ne']

/-- The scalar profile is bounded above by `2`.  It does not prove the bound
is attained or sharp on any finite interval. -/
lemma phi_lt_two (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : 0 ≤ r) : phi r0 r < 2 := by
  unfold phi
  by_cases h : r ≤ r0
  · rw [if_pos h]
    have hle : r / r0 ≤ 1 := (div_le_one hr0).mpr h
    linarith
  · rw [if_neg h]
    have hlt : r0 < r := lt_of_not_ge h
    have hrpos : 0 < r := lt_trans hr0 hlt
    have hpos : 0 < r0 / r := div_pos hr0 hrpos
    linarith

/-- The radial contraction maps every point strictly inside the open ball of
radius `2`.  It does not prove that the image fills the ball. -/
lemma norm_radial_lt_two (r0 : ℝ) (hr0 : 0 < r0) (x : R3) :
    ‖radial r0 x‖ < 2 := by
  have hnorm : ‖radial r0 x‖ = σ r0 ‖x‖ * ‖x‖ := norm_radial r0 hr0 x
  have hmul : σ r0 ‖x‖ * ‖x‖ = phi r0 ‖x‖ :=
    sigma_mul_eq_phi (r0 := r0) (hr0 := hr0) (r := ‖x‖) (norm_nonneg x)
  rw [hnorm, hmul]
  exact phi_lt_two (r0 := r0) (hr0 := hr0) (r := ‖x‖) (norm_nonneg x)

/-- Scalar left-inverse identity: `τ r0 (σ r0 r * r) * σ r0 r = 1` for `r ≥ 0`,
provided `r0 > 0`.  It does not prove the vector-level inverse identity. -/
lemma tau_mul_sigma (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : 0 ≤ r) :
    τ r0 (σ r0 r * r) * σ r0 r = 1 := by
  by_cases h : r ≤ r0
  · have hσ : σ r0 r = 1 / r0 := by simp [σ, h]
    have hs : σ r0 r * r = r / r0 := by
      rw [hσ]
      field_simp [hr0.ne']
    have hsle : σ r0 r * r ≤ 1 := by
      rw [hs]
      exact (div_le_one hr0).mpr h
    rw [τ, if_pos hsle, hσ]
    field_simp [hr0.ne']
  · have hlt : r0 < r := lt_of_not_ge h
    have hrpos : 0 < r := lt_trans hr0 hlt
    have hσ : σ r0 r = 2 / r - r0 / r ^ 2 := by simp [σ, h]
    have hs : σ r0 r * r = 2 - r0 / r := by
      rw [hσ]
      field_simp [hrpos.ne']
    have hdiv : r0 / r < 1 := (div_lt_one hrpos).mpr hlt
    have hsgt : 1 < σ r0 r * r := by
      rw [hs]
      linarith
    have hsle : ¬ σ r0 r * r ≤ 1 := not_le.mpr hsgt
    rw [τ, if_neg hsle, hs]
    have hprod : (2 - r0 / r) * (2 - (2 - r0 / r)) = r0 * σ r0 r := by
      rw [hσ]
      field_simp [hrpos.ne']
      ring
    rw [hprod]
    have hσne : σ r0 r ≠ 0 := (sigma_pos r0 hr0 hr).ne'
    field_simp [hr0.ne', hσne]

/-- Scalar right-inverse identity: `σ r0 (τ r0 s * s) * τ r0 s = 1` for `s < 2`,
provided `r0 > 0`.  It does not prove the vector-level inverse identity or
anything for `s ≥ 2`. -/
lemma sigma_mul_tau (r0 : ℝ) (hr0 : 0 < r0) {s : ℝ} (hs2 : s < 2) :
    σ r0 (τ r0 s * s) * τ r0 s = 1 := by
  by_cases h : s ≤ 1
  · have hτ : τ r0 s = r0 := by simp [τ, h]
    have hle : τ r0 s * s ≤ r0 := by
      rw [hτ]
      simpa using mul_le_mul_of_nonneg_left h hr0.le
    have hσ : σ r0 (τ r0 s * s) = 1 / r0 := by simp [σ, hle]
    rw [hσ, hτ]
    field_simp [hr0.ne']
  · have h1 : 1 < s := lt_of_not_ge h
    have hspos : 0 < s := lt_trans zero_lt_one h1
    have h2s_pos : 0 < 2 - s := by linarith
    have h2s : 2 - s ≠ 0 := ne_of_gt h2s_pos
    have h2s_lt1 : 2 - s < 1 := by linarith
    have hτ : τ r0 s = r0 / (s * (2 - s)) := by simp [τ, h]
    have hts : τ r0 s * s = r0 / (2 - s) := by
      rw [hτ]
      field_simp [hspos.ne', h2s]
    have hgt : r0 < τ r0 s * s := by
      rw [hts]
      rw [lt_div_iff₀ h2s_pos]
      nlinarith
    have hσ : σ r0 (τ r0 s * s) =
        2 / (τ r0 s * s) - r0 / (τ r0 s * s) ^ 2 := by
      simp [σ, not_le.mpr hgt]
    rw [hσ, hts, hτ]
    field_simp [hspos.ne', h2s, hr0.ne']
    ring

/-- The inverse map composed on the left of the contraction is the identity
on all of `ℝ³`.  It does not prove regularity of either map or surjectivity
onto the ball of radius `2`. -/
lemma radialInv_radial (r0 : ℝ) (hr0 : 0 < r0) (x : R3) :
    radialInv r0 (radial r0 x) = x := by
  rw [radialInv, norm_radial r0 hr0 x, radial, smul_smul,
    tau_mul_sigma r0 hr0 (norm_nonneg x), one_smul]

/-- The contraction composed on the left of the inverse is the identity on the
open ball of radius `2`.  It does not prove the identity outside that ball. -/
lemma radial_radialInv (r0 : ℝ) (hr0 : 0 < r0) {y : R3}
    (hy : y ∈ Metric.ball 0 2) : radial r0 (radialInv r0 y) = y := by
  have hs : ‖y‖ < 2 := by simpa [Metric.mem_ball] using hy
  have hτpos : 0 < τ r0 ‖y‖ := tau_pos r0 hr0 hs
  rw [radial, radialInv, norm_smul, Real.norm_eq_abs, abs_of_pos hτpos, smul_smul,
    sigma_mul_tau r0 hr0 hs, one_smul]

/-- `C¹` regularity of the three-dimensional contraction `radial r0` on all of
`ℝ³`, including the origin and the seam sphere `‖x‖ = r0`.  It proves only
`C¹` regularity; it does not prove `C²` regularity, and
`not_contDiffAt_two_radial` below shows `C²` fails on the seam sphere. -/
lemma contDiff_radial (r0 : ℝ) (hr0 : 0 < r0) : ContDiff ℝ 1 (radial r0) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : ‖x‖ < r0
  · have hopen : IsOpen {y : R3 | ‖y‖ < r0} :=
      isOpen_lt continuous_norm continuous_const
    have hev : radial r0 =ᶠ[𝓝 x] fun y : R3 => (1 / r0) • y := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      have hyle : ‖y‖ ≤ r0 := le_of_lt hy
      simp [radial, σ, hyle]
    have hlin : ContDiffAt ℝ 1 (fun y : R3 => (1 / r0) • y) x :=
      (contDiff_const_smul (F := R3) (1 / r0)).contDiffAt
    exact hlin.congr_of_eventuallyEq hev
  · have hxge : r0 ≤ ‖x‖ := le_of_not_gt hx
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hxge
      linarith
    have hnorm : ContDiffAt ℝ 1 (fun y : R3 => ‖y‖) x := contDiffAt_norm ℝ hxne
    have hσ : ContDiffAt ℝ 1 (σ r0) ‖x‖ := (contDiff_sigma r0 hr0).contDiffAt
    have hcomp : ContDiffAt ℝ 1 (fun y : R3 => σ r0 ‖y‖) x := hσ.comp x hnorm
    have hsmul : ContDiffAt ℝ 1 (fun y : R3 => σ r0 ‖y‖ • y) x :=
      hcomp.smul (contDiffAt_id : ContDiffAt ℝ 1 (fun y : R3 => y) x)
    change ContDiffAt ℝ 1 (fun y : R3 => σ r0 ‖y‖ • y) x
    exact hsmul

/-- `C¹` regularity of `radialInv r0` on the open ball of radius `2`.  It does
not prove regularity on all of `ℝ³` or at points of norm at least `2`. -/
lemma contDiffOn_radialInv (r0 : ℝ) (hr0 : 0 < r0) :
    ContDiffOn ℝ 1 (radialInv r0) (Metric.ball 0 2) := by
  intro y hy
  have hy2 : ‖y‖ < 2 := by simpa [Metric.mem_ball] using hy
  by_cases h1 : ‖y‖ < 1
  · have hopen : IsOpen {z : R3 | ‖z‖ < 1} :=
      isOpen_lt continuous_norm continuous_const
    have hev : radialInv r0 =ᶠ[𝓝 y] fun z : R3 => r0 • z := by
      filter_upwards [hopen.mem_nhds h1] with z hz
      have hzle : ‖z‖ ≤ 1 := le_of_lt hz
      simp [radialInv, τ, hzle]
    have hlin : ContDiffAt ℝ 1 (fun z : R3 => r0 • z) y :=
      (contDiff_const_smul (F := R3) r0).contDiffAt
    exact (hlin.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hy1 : 1 ≤ ‖y‖ := le_of_not_gt h1
    have hyne : y ≠ 0 := by
      intro hy0
      rw [hy0, norm_zero] at hy1
      linarith
    have hnorm : ContDiffAt ℝ 1 (fun z : R3 => ‖z‖) y := contDiffAt_norm ℝ hyne
    have hτopen : Iio (2 : ℝ) ∈ 𝓝 ‖y‖ :=
      isOpen_Iio.mem_nhds (mem_Iio.mpr hy2)
    have hτ : ContDiffAt ℝ 1 (τ r0) ‖y‖ :=
      (contDiffOn_tau r0 hr0).contDiffAt hτopen
    have hcomp : ContDiffAt ℝ 1 (fun z : R3 => τ r0 ‖z‖) y := hτ.comp y hnorm
    have hsmul : ContDiffAt ℝ 1 (fun z : R3 => τ r0 ‖z‖ • z) y :=
      hcomp.smul (contDiffAt_id : ContDiffAt ℝ 1 (fun z : R3 => z) y)
    have hrad : ContDiffAt ℝ 1 (radialInv r0) y := by
      change ContDiffAt ℝ 1 (fun z : R3 => τ r0 ‖z‖ • z) y
      exact hsmul
    exact hrad.contDiffWithinAt

/-- The contraction packaged as an `OpenPartialHomeomorph` from `ℝ³` onto the
open ball of radius `2`, with source `Set.univ` and target `Metric.ball 0 2`.
This packages the bijection together with the regularity of both directions;
it does not provide higher smoothness, which fails at the seam sphere. -/
def radialHomeomorph (r0 : ℝ) (hr0 : 0 < r0) : OpenPartialHomeomorph R3 R3 where
  toFun := radial r0
  invFun := radialInv r0
  source := Set.univ
  target := Metric.ball 0 2
  map_source' := by
    intro x _hx
    rw [Metric.mem_ball, dist_zero_right]
    exact norm_radial_lt_two r0 hr0 x
  map_target' := by
    intro y _hy
    exact Set.mem_univ y
  left_inv' := by
    intro x _hx
    exact radialInv_radial r0 hr0 x
  right_inv' := by
    intro y hy
    exact radial_radialInv r0 hr0 hy
  open_source := isOpen_univ
  open_target := Metric.isOpen_ball
  continuousOn_toFun := (contDiff_radial r0 hr0).continuous.continuousOn
  continuousOn_invFun := (contDiffOn_radialInv r0 hr0).continuousOn

/-- Outer radial profile `f r0 r = 2 - r0 / r`. -/
def f (r0 r : ℝ) : ℝ := 2 - r0 / r

/-- Derivative of the outer profile: `f'(r) = r0 / r ^ 2`. -/
def fDeriv (r0 r : ℝ) : ℝ := r0 / r ^ 2

/-- The candidate closed-form Jacobian of the radial contraction at `x`.
For `‖x‖ < r0` it is the linear map with matrix `I / r0`.  For `‖x‖ ≥ r0`
its coefficient decomposition is
`(f(r) / r) * I + (f'(r) / r ^ 2 - f(r) / r ^ 3) * x xᵀ`, where `f r0 r = 2 - r0 / r`
and `fDeriv r0 r = r0 / r ^ 2`.  At the seam `r = r0` the rank-one
coefficient is `0` and both branches agree. -/
def jacobian (r0 : ℝ) (x : R3) : R3 →L[ℝ] R3 :=
  if ‖x‖ < r0 then
    (1 / r0) • ContinuousLinearMap.id ℝ R3
  else
    (f r0 ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ R3 +
      (fDeriv r0 ‖x‖ / ‖x‖ ^ 2 - f r0 ‖x‖ / ‖x‖ ^ 3) •
        (innerSL ℝ x).smulRight x

/-- Inner-branch Jacobian evaluation for `‖x‖ < r0`.  It does not prove that
`jacobian r0 x` is the Fréchet derivative of `radial r0` at `x`. -/
lemma jacobian_of_lt (r0 : ℝ) (x : R3) (hx : ‖x‖ < r0) :
    jacobian r0 x = (1 / r0) • ContinuousLinearMap.id ℝ R3 := by
  simp [jacobian, hx]

/-- Outer-branch Jacobian evaluation for `r0 ≤ ‖x‖`.  It does not prove that
`jacobian r0 x` is the Fréchet derivative of `radial r0` at `x`. -/
lemma jacobian_of_ge (r0 : ℝ) (x : R3) (hx : r0 ≤ ‖x‖) :
    jacobian r0 x =
      (f r0 ‖x‖ / ‖x‖) • ContinuousLinearMap.id ℝ R3 +
        (fDeriv r0 ‖x‖ / ‖x‖ ^ 2 - f r0 ‖x‖ / ‖x‖ ^ 3) •
          (innerSL ℝ x).smulRight x := by
  simp [jacobian, not_lt.mpr hx]

/-- Fréchet derivative of the Euclidean norm at a nonzero point.  It does not
prove differentiability of the norm at the origin. -/
lemma hasFDerivAt_norm {x : R3} (hx : x ≠ 0) :
    HasFDerivAt (fun y : R3 => ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : R3 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hnsq : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hsqrt := hsq.sqrt hnsq
  have hfun : (fun y : R3 => ‖y‖) = fun y : R3 => √(‖y‖ ^ 2) := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg y)]
  rw [hfun]
  convert hsqrt using 1
  ext v
  rw [Real.sqrt_sq (norm_nonneg x)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hne]
  ring

/-- Outer-branch scalar coefficient equals `σ`: for `r0 ≤ r`, `f r0 r / r = σ r0 r`.
It does not cover the inner branch `r < r0`. -/
lemma outer_scalar_eq_sigma (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : r0 ≤ r) :
    f r0 r / r = σ r0 r := by
  by_cases heq : r = r0
  · rw [heq]
    unfold f σ
    rw [if_pos le_rfl]
    field_simp [hr0.ne']
    norm_num
  · have hgt : r0 < r := lt_of_le_of_ne hr (Ne.symm heq)
    have hrpos : 0 < r := lt_of_lt_of_le hr0 hr
    rw [σ, if_neg (not_le.mpr hgt)]
    unfold f
    field_simp [hrpos.ne']

/-- Outer-branch rank-one coefficient equals `σDeriv / r`: for `r0 ≤ r`,
`f'(r)/r^2 - f(r)/r^3 = σDeriv r0 r / r`.  This identity is the corrected
Jacobian coefficient; the earlier printed form `f'(r)/r - f(r)/r^2` does not
satisfy it for `r > r0`.  It does not prove the historical form or the inner
branch coefficient. -/
lemma outer_rank_eq_sigmaDeriv (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : r0 ≤ r) :
    fDeriv r0 r / r ^ 2 - f r0 r / r ^ 3 = σDeriv r0 r / r := by
  have hrpos : 0 < r := lt_of_lt_of_le hr0 hr
  by_cases heq : r = r0
  · rw [heq]
    unfold fDeriv f σDeriv
    rw [if_pos le_rfl]
    field_simp [hr0.ne']
    ring
  · have hgt : r0 < r := lt_of_le_of_ne hr (Ne.symm heq)
    have hrpos' : 0 < r := lt_of_lt_of_le hr0 hr
    rw [σDeriv, if_neg (not_le.mpr hgt)]
    unfold fDeriv f
    field_simp [hrpos'.ne']
    ring

/-- Fréchet derivative of `radial r0` at a nonzero point, in the form obtained
from the chain rule through `σ r0` and the norm.  It does not cover the origin
`x = 0`. -/
lemma hasFDerivAt_radial_ne_zero (r0 : ℝ) (hr0 : 0 < r0) {x : R3} (hx : x ≠ 0) :
    HasFDerivAt (radial r0)
      ((σ r0 ‖x‖) • ContinuousLinearMap.id ℝ R3 +
        (σDeriv r0 ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x) x := by
  have hnorm : HasFDerivAt (fun y : R3 => ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x :=
    hasFDerivAt_norm hx
  have hσ : HasDerivAt (σ r0) (σDeriv r0 ‖x‖) ‖x‖ :=
    hasDerivAt_sigma r0 hr0 ‖x‖
  have hdiffNorm : HasFDerivAt (fun y : R3 => σ r0 ‖y‖)
      ((σDeriv r0 ‖x‖) • ((1 / ‖x‖) • innerSL ℝ x)) x := by
    simpa [Function.comp_def] using hσ.comp_hasFDerivAt x hnorm
  have hsmul := hdiffNorm.smul (hasFDerivAt_id x)
  have hD : (σDeriv r0 ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x)).smulRight x
      = (σDeriv r0 ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x := by
    ext v
    simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply]
    ring
  have hsmul' : HasFDerivAt (fun y : R3 => σ r0 ‖y‖ • y)
      ((σ r0 ‖x‖) • ContinuousLinearMap.id ℝ R3 +
        (σDeriv r0 ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x) x := by
    have hD' : (σDeriv r0 ‖x‖ • ((1 / ‖x‖) • innerSL ℝ x)).smulRight (id x)
        = (σDeriv r0 ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x := by
      simpa using hD
    have hfun : ((fun y : R3 => σ r0 ‖y‖) • (id : R3 → R3))
        = fun y : R3 => σ r0 ‖y‖ • y := rfl
    rw [hfun] at hsmul
    rw [hD'] at hsmul
    exact hsmul
  change HasFDerivAt (fun y : R3 => σ r0 ‖y‖ • y) _ x
  exact hsmul'

/-- **Corrected Jacobian theorem.**  At every `x ∈ ℝ³` — including the origin
and the seam sphere `‖x‖ = r0` — the contraction `radial r0` has Fréchet
derivative `jacobian r0 x`, whose outer branch uses the corrected rank-one
coefficient `f'(r)/r^2 - f(r)/r^3` (not the historical erroneous
`f'(r)/r - f(r)/r^2`).  This does not prove `C²` regularity (indeed the next
theorem shows `C²` fails at the seam). -/
theorem hasFDerivAt_radial (r0 : ℝ) (hr0 : 0 < r0) (x : R3) :
    HasFDerivAt (radial r0) (jacobian r0 x) x := by
  by_cases hxlt : ‖x‖ < r0
  · have hopen : IsOpen {y : R3 | ‖y‖ < r0} :=
      isOpen_lt continuous_norm continuous_const
    have hev : radial r0 =ᶠ[𝓝 x] fun y : R3 => (1 / r0) • y := by
      filter_upwards [hopen.mem_nhds hxlt] with y hy
      have hyle : ‖y‖ ≤ r0 := le_of_lt hy
      simp [radial, σ, hyle]
    have hlin : HasFDerivAt (fun y : R3 => (1 / r0) • y)
        ((1 / r0) • ContinuousLinearMap.id ℝ R3) x := by
      simpa [Pi.smul_def, id] using
        (hasFDerivAt_id (𝕜 := ℝ) (E := R3) x).const_smul (1 / r0)
    have h := hlin.congr_of_eventuallyEq hev
    have hjac : jacobian r0 x = (1 / r0) • ContinuousLinearMap.id ℝ R3 :=
      jacobian_of_lt r0 x hxlt
    rw [hjac]
    exact h
  · have hxge : r0 ≤ ‖x‖ := le_of_not_gt hxlt
    have hxne : x ≠ 0 := by
      intro hx0
      rw [hx0, norm_zero] at hxge
      linarith
    have hne := hasFDerivAt_radial_ne_zero r0 hr0 hxne
    have hjacEq : jacobian r0 x =
        (σ r0 ‖x‖) • ContinuousLinearMap.id ℝ R3 +
          (σDeriv r0 ‖x‖ / ‖x‖) • (innerSL ℝ x).smulRight x := by
      have hs := outer_scalar_eq_sigma r0 hr0 hxge
      have hrk := outer_rank_eq_sigmaDeriv r0 hr0 hxge
      rw [jacobian, if_neg hxlt, hs, hrk]
    rw [hjacEq]
    exact hne

/-- Derivative of the scalar profile `phi r0` at every real `r`, including
the seam `r = r0` (derivative `1 / r0`).  It does not prove that the derivative
is differentiable at the seam (in fact it is not). -/
lemma hasDerivAt_phi (r0 : ℝ) (hr0 : 0 < r0) (r : ℝ) :
    HasDerivAt (phi r0) (phiDeriv r0 r) r := by
  rcases lt_trichotomy r r0 with hlt | heq | hgt
  · have hev : phi r0 =ᶠ[𝓝 r] fun t : ℝ => t / r0 := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
      have htt : t < r0 := ht
      simp [phi, le_of_lt htt]
    have hderiv : HasDerivAt (fun t : ℝ => t / r0) (1 / r0) r :=
      (hasDerivAt_id' r).div_const r0
    have h := hderiv.congr_of_eventuallyEq hev
    simpa [phiDeriv, le_of_lt hlt] using h
  · subst r
    have hleft : slope (phi r0) r0 =ᶠ[𝓝[<] r0] fun _ => 1 / r0 := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyr : y < r0 := hy
      have hsub : y - r0 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hyr)
      have hphiy : phi r0 y = y / r0 := by simp [phi, le_of_lt hyr]
      have hphix : phi r0 r0 = 1 := by simp [phi, hr0.ne']
      rw [slope_def_field, hphiy, hphix]
      field_simp [hr0.ne', hsub]
    have hright : slope (phi r0) r0 =ᶠ[𝓝[>] r0] fun y : ℝ => 1 / y := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hyr : r0 < y := hy
      have hypos : 0 < y := lt_trans hr0 hyr
      have hsub : y - r0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyr)
      have hphiy : phi r0 y = 2 - r0 / y := by simp [phi, not_le.mpr hyr]
      have hphix : phi r0 r0 = 1 := by simp [phi, hr0.ne']
      rw [slope_def_field, hphiy, hphix]
      field_simp [hr0.ne', hypos.ne', hsub]
      ring
    have hcont : ContinuousAt (fun y : ℝ => 1 / y) r0 :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) r0).div
        (continuousAt_id : ContinuousAt (fun y : ℝ => y) r0) hr0.ne'
    have hlimR : Tendsto (fun y : ℝ => 1 / y) (𝓝[>] r0) (𝓝 (1 / r0)) := by
      have hcw : ContinuousWithinAt (fun y : ℝ => 1 / y) (Ioi r0) r0 :=
        hcont.continuousWithinAt.mono (subset_univ _)
      simpa using hcw.tendsto
    have hleft' : Tendsto (slope (phi r0) r0) (𝓝[<] r0) (𝓝 (1 / r0)) :=
      tendsto_const_nhds.congr' hleft.symm
    have hright' : Tendsto (slope (phi r0) r0) (𝓝[>] r0) (𝓝 (1 / r0)) :=
      hlimR.congr' hright.symm
    have hd := hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft', hright'⟩
    simpa [phiDeriv] using hd
  · have hev : phi r0 =ᶠ[𝓝 r] fun t : ℝ => 2 - r0 / t := by
      filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hgt)] with t ht
      have htt : r0 < t := ht
      simp [phi, not_le.mpr htt]
    have hrpos : 0 < r := lt_trans hr0 hgt
    have hdiv : HasDerivAt (fun t : ℝ => r0 / t) (-(r0) / r ^ 2) r := by
      have h := (hasDerivAt_const (x := r) (c := r0)).div (hasDerivAt_id' r) hrpos.ne'
      simpa [Pi.div_def] using h
    have hderiv : HasDerivAt (fun t : ℝ => 2 - r0 / t) (r0 / r ^ 2) r := by
      have h := (hasDerivAt_const (x := r) (c := (2 : ℝ))).sub hdiv
      have hderiv0 : (0 : ℝ) - (-(r0) / r ^ 2) = r0 / r ^ 2 := by ring
      rw [hderiv0] at h
      simpa [Pi.sub_def] using h
    have h := hderiv.congr_of_eventuallyEq hev
    simpa [phiDeriv, not_le.mpr hgt] using h

/-- The derivative of `phi r0` in closed form.  It does not prove continuity
or differentiability of `deriv (phi r0)`. -/
lemma deriv_phi (r0 : ℝ) (hr0 : 0 < r0) (r : ℝ) :
    deriv (phi r0) r = phiDeriv r0 r :=
  (hasDerivAt_phi r0 hr0 r).deriv

/-- The derivative of `phi r0` is not differentiable at the seam `r0`:
its one-sided difference quotients tend to `0` from below and to `-2 / r0 ^ 2`
from above.  It does not prove that `phi r0` itself fails to be
differentiable. -/
lemma not_differentiableAt_deriv_phi (r0 : ℝ) (hr0 : 0 < r0) :
    ¬ DifferentiableAt ℝ (deriv (phi r0)) r0 := by
  intro hdiff
  have hderivAt : HasDerivAt (deriv (phi r0))
      (deriv (deriv (phi r0)) r0) r0 := hdiff.hasDerivAt
  have hboth := hasDerivAt_iff_tendsto_slope_left_right.mp hderivAt
  have hdx : deriv (phi r0) r0 = 1 / r0 := by
    rw [deriv_phi r0 hr0 r0]
    simp [phiDeriv]
  have hleft : slope (deriv (phi r0)) r0 =ᶠ[𝓝[<] r0] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyr : y < r0 := hy
    have hdy : deriv (phi r0) y = 1 / r0 := by
      rw [deriv_phi r0 hr0 y]
      simp [phiDeriv, le_of_lt hyr]
    rw [slope_def_field, hdy, hdx]
    ring
  have hright : slope (deriv (phi r0)) r0 =ᶠ[𝓝[>] r0]
      fun y : ℝ => -(y + r0) / (r0 * y ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hyr : r0 < y := hy
    have hypos : 0 < y := lt_trans hr0 hyr
    have hsub : y - r0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hyr)
    have hdy : deriv (phi r0) y = r0 / y ^ 2 := by
      rw [deriv_phi r0 hr0 y]
      simp [phiDeriv, not_le.mpr hyr]
    rw [slope_def_field, hdy, hdx]
    field_simp [hr0.ne', hypos.ne', hsub]
    ring
  have hcont : ContinuousAt (fun y : ℝ => -(y + r0) / (r0 * y ^ 2)) r0 := by
    have hsum : ContinuousAt (fun y : ℝ => -(y + r0)) r0 :=
      ((continuousAt_id : ContinuousAt (fun y : ℝ => y) r0).add
        (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) r0)).neg
    have hden : ContinuousAt (fun y : ℝ => r0 * y ^ 2) r0 :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => r0) r0).mul
        ((continuousAt_id : ContinuousAt (fun y : ℝ => y) r0).pow 2)
    exact hsum.div hden (mul_ne_zero hr0.ne' (pow_ne_zero 2 hr0.ne'))
  have hval : -(r0 + r0) / (r0 * r0 ^ 2) = -2 / r0 ^ 2 := by
    field_simp [hr0.ne']
    ring
  have hcw : ContinuousWithinAt (fun y : ℝ => -(y + r0) / (r0 * y ^ 2))
      (Ioi r0) r0 := hcont.continuousWithinAt.mono (subset_univ _)
  have hlimR : Tendsto (fun y : ℝ => -(y + r0) / (r0 * y ^ 2))
      (𝓝[>] r0) (𝓝 (-2 / r0 ^ 2)) := by
    have htend := hcw.tendsto
    simpa only [hval] using htend
  have hleft' : Tendsto (slope (deriv (phi r0)) r0) (𝓝[<] r0) (𝓝 0) :=
    tendsto_const_nhds.congr' hleft.symm
  have hright' : Tendsto (slope (deriv (phi r0)) r0) (𝓝[>] r0)
      (𝓝 (-2 / r0 ^ 2)) := hlimR.congr' hright.symm
  have hd0 : (0 : ℝ) = deriv (deriv (phi r0)) r0 :=
    tendsto_nhds_unique hleft' hboth.1
  have hd2 : (-2 / r0 ^ 2) = deriv (deriv (phi r0)) r0 :=
    tendsto_nhds_unique hright' hboth.2
  have heq : (0 : ℝ) = -2 / r0 ^ 2 := hd0.trans hd2.symm
  have hneg : -2 / r0 ^ 2 < 0 := by
    have hpos : 0 < 2 / r0 ^ 2 := div_pos two_pos (pow_pos hr0 2)
    have : -2 / r0 ^ 2 = -(2 / r0 ^ 2) := by ring
    rw [this]
    linarith
  linarith

/-- `phi r0` is not `C²` at the seam `r0`.  It does not prove failure of `C²`
regularity at any point other than `r0`. -/
lemma not_contDiffAt_two_phi (r0 : ℝ) (hr0 : 0 < r0) :
    ¬ ContDiffAt ℝ 2 (phi r0) r0 := by
  intro h
  have hd : ContDiffAt ℝ 1 (deriv (phi r0)) r0 := by
    have hmn : (1 : ℕ∞ω) + 1 ≤ 2 := by norm_num
    exact h.derivWithin (m := 1) hmn
  exact not_differentiableAt_deriv_phi r0 hr0 hd.differentiableAt_one

/-- A standard basis vector of `ℝ³`: the first coordinate vector. -/
def e0 : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

/-- The standard basis vector `e0` has unit norm.  It does not prove any
statement about the other coordinate vectors. -/
lemma norm_e0 : ‖e0‖ = 1 := by
  simpa [e0] using
    (PiLp.norm_single (p := 2) (i := (0 : Fin 3)) (b := (1 : ℝ)))

/-- Along the line `t ↦ t • e0` near `r0 > 0`, the projection of the contraction
onto `e0` equals the scalar profile `phi r0`.  It does not prove `C²`
regularity of the projected line. -/
lemma inner_e0_radial_line (r0 : ℝ) (hr0 : 0 < r0) :
    (fun t : ℝ => innerSL ℝ e0 (radial r0 (t • e0))) =ᶠ[𝓝 r0] phi r0 := by
  filter_upwards [isOpen_Ioi.mem_nhds (mem_Ioi.mpr hr0)] with t ht
  have htpos : 0 < t := ht
  have hnorm : ‖t • e0‖ = t := by
    rw [norm_smul, norm_e0, Real.norm_eq_abs, abs_of_pos htpos, mul_one]
  have he0 : innerSL ℝ e0 e0 = 1 := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, norm_e0]
    norm_num
  have hinner : innerSL ℝ e0 (radial r0 (t • e0)) = σ r0 t * t := by
    rw [radial, hnorm, map_smul, map_smul, he0]
    simp [smul_eq_mul]
  rw [hinner, sigma_mul_eq_phi r0 hr0 htpos.le]

/-- **Seam non-smoothness.**  The radial contraction `radial r0` is not `C²` at
the seam point `r0 • e0`.  Combined with `contDiff_radial`, the map is `C¹` but
not `C²` there.  It does not prove failure of `C²` regularity at points off the
seam sphere `‖x‖ = r0`. -/
theorem not_contDiffAt_two_radial (r0 : ℝ) (hr0 : 0 < r0) :
    ¬ ContDiffAt ℝ 2 (radial r0) (r0 • e0) := by
  intro hcont
  have hid : ContDiff ℝ 2 (fun t : ℝ => t) := contDiff_id (E := ℝ)
  have hlin : ContDiff ℝ 2 (fun t : ℝ => t • e0) := hid.smul_const e0
  have hcomp : ContDiffAt ℝ 2 (fun t : ℝ => radial r0 (t • e0)) r0 := by
    have h := ContDiffAt.comp (x := r0) (f := fun t : ℝ => t • e0)
      (g := fun x : R3 => radial r0 x) hcont hlin.contDiffAt
    simpa only [Function.comp_def] using h
  have hproj : ContDiffAt ℝ 2
      (fun t : ℝ => innerSL ℝ e0 (radial r0 (t • e0))) r0 := by
    have hprojlin : ContDiff ℝ 2 (fun x : R3 => innerSL ℝ e0 x) :=
      (innerSL ℝ e0).contDiff
    exact hprojlin.contDiffAt.comp r0 hcomp
  have hphi : ContDiffAt ℝ 2 (phi r0) r0 :=
    hproj.congr_of_eventuallyEq (inner_e0_radial_line r0 hr0).symm
  exact not_contDiffAt_two_phi r0 hr0 hphi

end RiemannWorldRadial3D
