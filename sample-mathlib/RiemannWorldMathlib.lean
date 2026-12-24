import Mathlib
import RiemannWorldEncoding
import RiemannWorldRadial3D
import RiemannWorldFrustum
import RiemannWorldCayleyIter
import RiemannWorldCholesky
import RiemannWorldSPDCurve
import RiemannWorldLorentz
import RiemannWorldCFM

/-!
# Riemann-World — Mathlib Proof Layer

Author of record: Kin Cheong Yim, Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

A second, stronger Lean 4 proof layer over the real numbers, built on
Mathlib. It accompanies the core-only exact-rational proof slice and
addresses the analytic, positive-definite, Cayley, arbitrary-dimension
hyperboloid and projective strengthenings recorded in `TOOLCHAIN.md`.

Every theorem below carries a doc comment stating what it proves, which
pillar it supports and what it does not prove. Each theorem is compiled by
`lake build` with no unfinished proof and no additional logical assumption.
-/

noncomputable section

open Filter Topology Set Matrix
open scoped ContDiff

namespace RiemannWorldMathlib

/-! ## Pillar 1 — Radial contraction profile over `ℝ` -/

/-- The real radial profile of the Pillar 1 ball contraction:
`phi r0 r = r / r0` inside the chart ball (`r ≤ r0`) and
`phi r0 r = 2 - r0 / r` outside it (`r > r0`).

This is the scalar radial factor of the three-dimensional map
`x ↦ phi r0 ‖x‖ · (x / ‖x‖)`. It is a definition, not a theorem. -/
def phi (r0 r : ℝ) : ℝ :=
  if r ≤ r0 then r / r0 else 2 - r0 / r

/-- The proposed real inverse radial profile: `u ↦ r0 * u` for `u ≤ 1` and
`u ↦ r0 / (2 - u)` for `u > 1`. It is a definition, not a theorem. -/
def phiInv (r0 u : ℝ) : ℝ :=
  if u ≤ 1 then r0 * u else r0 / (2 - u)

/-- Pillar 1 seam value: for nonzero `r0`, the real profile at the chart
radius evaluates to `1`. Proves the value at the seam only; it does not prove
continuity or differentiability, which are separate theorems below. -/
theorem phi_seam_value (r0 : ℝ) (hr0 : r0 ≠ 0) : phi r0 r0 = 1 := by
  simp [phi, hr0]

/-- Pillar 1 nonnegativity: for `r0 > 0`, the real profile maps nonnegative
radii to nonnegative values. This proves nonnegativity of the scalar radial
factor only; it does not itself prove the three-dimensional norm identity. -/
theorem phi_nonneg (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ phi r0 r := by
  unfold phi
  split_ifs with h
  · exact div_nonneg hr hr0.le
  · have hlt : r0 < r := lt_of_not_ge h
    have hrpos : 0 < r := lt_trans hr0 hlt
    have hdiv : r0 / r ≤ 1 := (div_le_one hrpos).mpr hlt.le
    linarith

/-- Pillar 1 upper bound: for `r0 > 0`, the real profile maps nonnegative
radii strictly below `2`. This proves the scalar range bound only; it does not
prove surjectivity onto `[0, 2)` by itself. -/
theorem phi_lt_two (r0 : ℝ) (hr0 : 0 < r0) {r : ℝ} (_hr : 0 ≤ r) :
    phi r0 r < 2 := by
  unfold phi
  split_ifs with h
  · have hle : r / r0 ≤ 1 := (div_le_one hr0).mpr h
    linarith
  · have hlt : r0 < r := lt_of_not_ge h
    have hrpos : 0 < r := lt_trans hr0 hlt
    have hpos : 0 < r0 / r := div_pos hr0 hrpos
    linarith

/-- Pillar 1 nonnegativity of the inverse profile: for `r0 > 0` and
`0 ≤ u < 2`, `phiInv r0 u` is nonnegative. This proves nonnegativity on the
target range only; it does not prove differentiability of the inverse. -/
theorem phiInv_nonneg (r0 : ℝ) (hr0 : 0 < r0) {u : ℝ} (hu0 : 0 ≤ u)
    (hu2 : u < 2) : 0 ≤ phiInv r0 u := by
  unfold phiInv
  split_ifs with h
  · exact mul_nonneg hr0.le hu0
  · exact div_nonneg hr0.le (by linarith)

/-- Pillar 1 left inverse over `ℝ`: for `r0 > 0` and every real `r`,
`phiInv r0 (phi r0 r) = r`. Together with `phi_phiInv` this gives the explicit
two-sided inverse of the radial profile. It does not prove differentiability
of the inverse or the full three-dimensional bijection. -/
theorem phiInv_phi (r0 : ℝ) (hr0 : 0 < r0) (r : ℝ) :
    phiInv r0 (phi r0 r) = r := by
  by_cases hr : r ≤ r0
  · have hphi : phi r0 r = r / r0 := by simp [phi, hr]
    have hle : r / r0 ≤ 1 := (div_le_one hr0).mpr hr
    rw [hphi]
    simp only [phiInv, ite_eq_left hle]
    field_simp [hr0.ne']
  · have hgt : r0 < r := lt_of_not_ge hr
    have hrpos : 0 < r := lt_trans hr0 hgt
    have hphi : phi r0 r = 2 - r0 / r := by simp [phi, hr]
    have hdivlt : r0 / r < 1 := (div_lt_one hrpos).mpr hgt
    have hnot : ¬ 2 - r0 / r ≤ 1 := by linarith
    rw [hphi]
    simp only [phiInv, ite_eq_right hnot]
    have h2 : 2 - (2 - r0 / r) = r0 / r := by ring
    rw [h2]
    field_simp [hr0.ne', hrpos.ne']

/-- Pillar 1 right inverse over `ℝ`: for `r0 > 0` and every `u < 2`,
`phi r0 (phiInv r0 u) = u`. Together with `phiInv_phi` this gives the explicit
two-sided inverse on the stated domains. It does not prove continuity of the
inverse profile nor any statement in dimension three. -/
theorem phi_phiInv (r0 : ℝ) (hr0 : 0 < r0) {u : ℝ} (hu2 : u < 2) :
    phi r0 (phiInv r0 u) = u := by
  by_cases hu : u ≤ 1
  · have hinv : phiInv r0 u = r0 * u := by simp [phiInv, hu]
    have hle : r0 * u ≤ r0 := by
      have h := mul_le_mul_of_nonneg_left hu hr0.le
      simpa using h
    rw [hinv]
    simp only [phi, ite_eq_left hle]
    field_simp [hr0.ne']
  · have hu1 : 1 < u := lt_of_not_ge hu
    have hpos : 0 < 2 - u := by linarith
    have hlt1 : 2 - u < 1 := by linarith
    have hgt : r0 < r0 / (2 - u) := by
      rw [lt_div_iff₀ hpos]
      have hmul : r0 * (2 - u) < r0 * 1 := mul_lt_mul_of_pos_left hlt1 hr0
      simpa using hmul
    have hinv : phiInv r0 u = r0 / (2 - u) := by simp [phiInv, hu]
    rw [hinv]
    simp only [phi, ite_eq_right (not_le.mpr hgt)]
    have h2 : 2 - r0 / (r0 / (2 - u)) = u := by
      field_simp [hr0.ne', hpos.ne']
      ring
    rw [h2]

/-- Pillar 1 continuity on `ℝ`: for `r0 > 0` the real radial profile is
continuous everywhere, including across the seam `r = r0`. This proves
continuity of the scalar profile only; it does not prove differentiability or
any statement about the three-dimensional map. -/
theorem continuous_phi (r0 : ℝ) (hr0 : 0 < r0) : Continuous (phi r0) := by
  have hfun : (fun r : ℝ => if r ≤ r0 then r / r0 else 2 - r0 / r) = phi r0 := rfl
  rw [← hfun]
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · exact (continuous_id.div_const r0).continuousOn
  · refine ContinuousOn.sub continuousOn_const
      (ContinuousOn.div continuousOn_const continuousOn_id ?_)
    intro r hr
    exact ne_of_gt (lt_of_lt_of_le hr0 hr)
  · intro r hr
    have hx : r = r0 := hr
    subst hx
    field_simp [hr0.ne']
    norm_num

/-- Pillar 1 differentiability at the seam: for `r0 > 0` the real radial
profile has derivative `1 / r0` at `r = r0`, so it is differentiable across
the piecewise branch point. This proves the one-dimensional seam derivative
only; it does not prove the three-dimensional derivative operator. -/
theorem hasDerivAt_phi_seam (r0 : ℝ) (hr0 : 0 < r0) :
    HasDerivAt (phi r0) (1 / r0) r0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · have heq : slope (phi r0) r0 =ᶠ[𝓝[<] r0] fun _ : ℝ => (1 / r0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy_le : y ≤ r0 := le_of_lt hy
      have hphi_y : phi r0 y = y / r0 := by simp [phi, hy_le]
      have hphi_r0 : phi r0 r0 = 1 := phi_seam_value r0 hr0.ne'
      have hne : y - r0 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hy)
      simp only [slope, hphi_y, hphi_r0, vsub_eq_sub, smul_eq_mul]
      field_simp [hr0.ne', hne]
    exact (tendsto_congr' heq).mpr tendsto_const_nhds
  · have heq : slope (phi r0) r0 =ᶠ[𝓝[>] r0] fun y : ℝ => (y : ℝ)⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hpos : 0 < y := lt_trans hr0 hy
      have hphi_y : phi r0 y = 2 - r0 / y := by
        have hny : ¬ y ≤ r0 := not_le.mpr hy
        simp [phi, hny]
      have hphi_r0 : phi r0 r0 = 1 := phi_seam_value r0 hr0.ne'
      have hne : y - r0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hy)
      simp only [slope, hphi_y, hphi_r0, vsub_eq_sub, smul_eq_mul]
      (field_simp [hpos.ne', hne]; ring)
    have htend : Tendsto (fun y : ℝ => y⁻¹) (𝓝[>] r0) (𝓝 (1 / r0)) := by
      have h : Tendsto (fun y : ℝ => y⁻¹) (𝓝[>] r0) (𝓝 r0⁻¹) :=
        (tendsto_inv₀ hr0.ne').mono_left nhdsWithin_le_nhds
      simpa [one_div] using h
    exact (tendsto_congr' heq).mpr htend

/-- Pillar 1 differentiability everywhere: for `r0 > 0` and every real `r`,
the profile has derivative `1 / r0` on `(-∞, r0]` and `r0 / r²` on
`(r0, ∞)`. This proves the one-dimensional derivative formula only; it does
not prove second derivatives or a three-dimensional derivative operator. -/
theorem hasDerivAt_phi (r0 : ℝ) (hr0 : 0 < r0) (r : ℝ) :
    HasDerivAt (phi r0) (if r ≤ r0 then 1 / r0 else r0 / r ^ 2) r := by
  by_cases h : r < r0
  · have hev : phi r0 =ᶠ[𝓝 r] fun y : ℝ => y / r0 := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      have hy_le : y ≤ r0 := le_of_lt hy
      simp [phi, hy_le]
    have hbase : HasDerivAt (fun y : ℝ => y / r0) (1 / r0) r := by
      simpa using (hasDerivAt_id r).div_const r0
    have hderiv : HasDerivAt (phi r0) (1 / r0) r :=
      hbase.congr_of_eventuallyEq hev
    simpa [le_of_lt h] using hderiv
  · by_cases hgt : r0 < r
    · have hev : phi r0 =ᶠ[𝓝 r] fun y : ℝ => 2 - r0 / y := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with y hy
        have hny : ¬ y ≤ r0 := not_le.mpr hy
        simp [phi, hny]
      have hrpos : 0 < r := lt_trans hr0 hgt
      have hbase : HasDerivAt (fun y : ℝ => 2 - r0 / y) (r0 / r ^ 2) r := by
        have h1 : HasDerivAt (fun y : ℝ => r0 / y) (-r0 / r ^ 2) r := by
          have hc : HasDerivAt (fun _ : ℝ => r0) 0 r := hasDerivAt_const r r0
          have hd : HasDerivAt (fun y : ℝ => y) 1 r := hasDerivAt_id r
          have hraw := HasDerivAt.fun_div hc hd hrpos.ne'
          have hval : (0 * r - r0 * 1) / r ^ 2 = -r0 / r ^ 2 := by
            field_simp [hrpos.ne']
            ring
          simpa using hraw.congr_deriv hval
        have h2 : HasDerivAt (fun y : ℝ => 2 - r0 / y) (r0 / r ^ 2) r := by
          have hsub := HasDerivAt.const_sub (2 : ℝ) h1
          have hval2 : -(-r0 / r ^ 2) = r0 / r ^ 2 := by ring
          simpa using hsub.congr_deriv hval2
        exact h2
      have hderiv : HasDerivAt (phi r0) (r0 / r ^ 2) r :=
        hbase.congr_of_eventuallyEq hev
      have hnot : ¬ r ≤ r0 := not_le.mpr hgt
      simpa [hnot] using hderiv
    · have hx : r = r0 := le_antisymm (not_lt.mp hgt) (le_of_not_gt h)
      rw [hx]
      simpa using hasDerivAt_phi_seam r0 hr0

/-- Pillar 1 explicit derivative: for `r0 > 0` the derivative of the real
radial profile is the piecewise function `1 / r0` on `(-∞, r0]` and
`r0 / r²` on `(r0, ∞)`. This identifies the derivative as a function; it does
not prove smoothness in dimension three. -/
theorem deriv_phi (r0 : ℝ) (hr0 : 0 < r0) :
    deriv (phi r0) = fun r : ℝ => if r ≤ r0 then 1 / r0 else r0 / r ^ 2 := by
  funext r
  exact (hasDerivAt_phi r0 hr0 r).deriv

/-- Pillar 1 continuity of the derivative: for `r0 > 0` the derivative of the
real radial profile is continuous everywhere. This proves first-order
continuity of the derivative only; it does not prove higher-order smoothness. -/
theorem continuous_deriv_phi (r0 : ℝ) (hr0 : 0 < r0) :
    Continuous (deriv (phi r0)) := by
  rw [deriv_phi r0 hr0]
  have hfun : (fun r : ℝ => if r ≤ r0 then 1 / r0 else r0 / r ^ 2) =
      fun r : ℝ => if (fun x : ℝ => x) r ≤ (fun _ : ℝ => r0) r then
        (fun _ : ℝ => 1 / r0) r else (fun x : ℝ => r0 / x ^ 2) r := rfl
  rw [hfun]
  refine continuous_if_le continuous_id continuous_const ?_ ?_ ?_
  · exact continuousOn_const
  · refine ContinuousOn.div continuousOn_const
      ((continuous_id.pow 2).continuousOn) ?_
    intro r hr
    have hpos : 0 < r := lt_of_lt_of_le hr0 hr
    exact pow_ne_zero 2 (ne_of_gt hpos)
  · intro r hr
    have hx : r = r0 := hr
    subst hx
    field_simp [hr0.ne']

/-- Pillar 1 global differentiability: for `r0 > 0` the real radial profile is
differentiable everywhere. This proves differentiability of the scalar
profile only; it does not prove the three-dimensional inverse or a
diffeomorphism theorem in higher dimension. -/
theorem differentiable_phi (r0 : ℝ) (hr0 : 0 < r0) :
    Differentiable ℝ (phi r0) :=
  fun r => (hasDerivAt_phi r0 hr0 r).differentiableAt

/-- Pillar 1 `C¹` regularity: for `r0 > 0` the real radial profile is
continuously differentiable on `ℝ`, i.e. `ContDiff ℝ 1 (phi r0)`. This proves
first-order continuous differentiability of the scalar profile only; it does
not prove real-analyticity at `0`, nor `C¹` regularity in dimension three. -/
theorem contDiff_phi (r0 : ℝ) (hr0 : 0 < r0) : ContDiff ℝ 1 (phi r0) :=
  contDiff_one_iff_deriv.mpr ⟨differentiable_phi r0 hr0, continuous_deriv_phi r0 hr0⟩

/-- Pillar 1 strict monotonicity: for `r0 > 0` the real radial profile is
strictly increasing on `[0, ∞)`. This proves monotonicity of the scalar radial
factor only; it does not prove monotonicity of any multi-dimensional map in a
coordinatewise order. -/
theorem strictMonoOn_phi (r0 : ℝ) (hr0 : 0 < r0) :
    StrictMonoOn (phi r0) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (continuous_phi r0 hr0).continuousOn ?_
  intro x hx
  have hxpos : 0 < x := by
    simpa [interior_Ici] using hx
  rw [deriv_phi r0 hr0]
  dsimp only
  split_ifs with h
  · exact one_div_pos.mpr hr0
  · have hx2 : 0 < x ^ 2 := by positivity
    exact div_pos hr0 hx2

/-- Pillar 1 monotonicity on `[0, ∞)`: for `r0 > 0` the real radial profile is
monotone on `[0, ∞)`, obtained from strict monotonicity. This proves
monotonicity of the scalar profile only; it does not prove any statement about
higher-dimensional orderings or inverse derivatives. -/
theorem monotoneOn_phi (r0 : ℝ) (hr0 : 0 < r0) :
    MonotoneOn (phi r0) (Set.Ici 0) :=
  (strictMonoOn_phi r0 hr0).monotoneOn

/-- Pillar 1 continuity of the inverse on its domain: for `r0 > 0` the inverse
profile `phiInv r0` is continuous on `(-∞, 2)`, including at the branch point
`u = 1` where both pieces meet at `r0`. This proves continuity of the inverse
profile only; it does not prove differentiability of the inverse. -/
theorem continuousOn_phiInv (r0 : ℝ) (_hr0 : 0 < r0) :
    ContinuousOn (phiInv r0) (Set.Iio 2) := by
  intro u hu
  have hc : ContinuousAt (phiInv r0) u := by
    by_cases h1 : u < 1
    · have heq : phiInv r0 =ᶠ[𝓝 u] fun v : ℝ => r0 * v := by
        filter_upwards [isOpen_Iio.mem_nhds h1] with v hv
        have hvle : v ≤ 1 := le_of_lt hv
        simp [phiInv, hvle]
      exact ((continuous_const.mul continuous_id).continuousAt).congr_of_eventuallyEq heq
    · by_cases h2 : u = 1
      · subst h2
        have hleft : ContinuousWithinAt (phiInv r0) (Set.Iio 1) 1 := by
          have heq : phiInv r0 =ᶠ[𝓝[Set.Iio 1] 1] fun v : ℝ => r0 * v := by
            filter_upwards [self_mem_nhdsWithin] with v hv
            have hvle : v ≤ 1 := le_of_lt hv
            simp [phiInv, hvle]
          have hcont : ContinuousWithinAt (fun v : ℝ => r0 * v) (Set.Iio 1) 1 :=
            (continuous_const.mul continuous_id).continuousAt.continuousWithinAt
          exact hcont.congr_of_eventuallyEq heq (by simp [phiInv])
        have hright : ContinuousWithinAt (phiInv r0) (Set.Ioi 1) 1 := by
          have heq : phiInv r0 =ᶠ[𝓝[Set.Ioi 1] 1] fun v : ℝ => r0 / (2 - v) := by
            filter_upwards [self_mem_nhdsWithin] with v hv
            have hnot : ¬ v ≤ 1 := not_le.mpr hv
            simp [phiInv, hnot]
          have hbase : ContinuousAt (fun v : ℝ => r0 / (2 - v)) 1 := by
            refine ContinuousAt.div continuousAt_const ?_ ?_
            · exact continuousAt_const.sub continuousAt_id
            · change (2 : ℝ) - 1 ≠ 0
              norm_num
          have hcont : ContinuousWithinAt (fun v : ℝ => r0 / (2 - v)) (Set.Ioi 1) 1 :=
            hbase.continuousWithinAt
          have h21 : (2 : ℝ) - 1 = 1 := by ring
          exact hcont.congr_of_eventuallyEq heq (by simp [phiInv, h21])
        exact (continuousAt_iff_continuous_left'_right').mpr ⟨hleft, hright⟩
      · have hu1 : 1 < u := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        have heq : phiInv r0 =ᶠ[𝓝 u] fun v : ℝ => r0 / (2 - v) := by
          filter_upwards [isOpen_Ioo.mem_nhds (show u ∈ Set.Ioo 1 2 from ⟨hu1, hu⟩)] with v hv
          have hnot : ¬ v ≤ 1 := not_le.mpr hv.1
          simp [phiInv, hnot]
        have hcont : ContinuousAt (fun v : ℝ => r0 / (2 - v)) u := by
          refine ContinuousAt.div continuousAt_const ?_ ?_
          · exact continuousAt_const.sub continuousAt_id
          · have hu' : u < 2 := hu
            exact sub_ne_zero.mpr (ne_of_gt hu')
        exact hcont.congr_of_eventuallyEq heq
  exact hc.continuousWithinAt

/-- The radial extension of the Pillar 1 profile to `ℝ³`, written on
`EuclideanSpace ℝ (Fin 3)` as a piecewise branch that avoids division by the
zero vector: `x ↦ (1 / r0) • x` for `‖x‖ ≤ r0` and
`x ↦ (2 / ‖x‖ - r0 / ‖x‖²) • x` for `r0 < ‖x‖`. It is a definition, not a
theorem. -/
def radial (r0 : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖x‖ ≤ r0 then (1 / r0) • x else (2 / ‖x‖ - r0 / ‖x‖ ^ 2) • x

/-- Pillar 1 agreement of the two forms: for `r0 > 0` and every `x : ℝ³`,
the piecewise map `radial r0` equals `(phi r0 ‖x‖ / ‖x‖) • x`, the radial
profile applied to `x` along its direction (with the value `0` at the origin
built into the convention `0 / 0 = 0`). This proves the scalar-vector identity
only; it does not prove a derivative or a diffeomorphism theorem. -/
theorem radial_eq_phi_smul (r0 : ℝ) (hr0 : 0 < r0) (x : EuclideanSpace ℝ (Fin 3)) :
    radial r0 x = (phi r0 ‖x‖ / ‖x‖) • x := by
  unfold radial
  by_cases h : ‖x‖ ≤ r0
  · rw [ite_eq_left h]
    by_cases hx : ‖x‖ = 0
    · have hx0 : x = 0 := norm_eq_zero.mp hx
      subst hx0
      simp [phi, hr0.le]
    · have hphi : phi r0 ‖x‖ = ‖x‖ / r0 := by simp [phi, h]
      rw [hphi]
      congr 1
      field_simp [hr0.ne', hx]
  · have hgt : r0 < ‖x‖ := lt_of_not_ge h
    rw [ite_eq_right h]
    have hnorm : ‖x‖ ≠ 0 := ne_of_gt (lt_trans hr0 hgt)
    have hphi : phi r0 ‖x‖ = 2 - r0 / ‖x‖ := by simp [phi, h]
    rw [hphi]
    congr 1
    field_simp [hr0.ne', hnorm]

/-- Pillar 1 continuity of the three-dimensional radial map: for `r0 > 0` the
map `x ↦ phi r0 ‖x‖ · (x / ‖x‖)`, extended by `0` at the origin, is
continuous on all of `ℝ³`. This proves continuity only; it does not prove a
global bijection onto the open ball of radius `2`, nor a `C¹` diffeomorphism,
nor compute the derivative operator at `‖x‖ = r0`. -/
theorem continuous_radial (r0 : ℝ) (hr0 : 0 < r0) :
    Continuous (radial r0) := by
  have hfun : radial r0 = fun x : EuclideanSpace ℝ (Fin 3) =>
      if (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖) x ≤ (fun _ => r0) x then
        (fun x : EuclideanSpace ℝ (Fin 3) => (1 / r0) • x) x
      else
        (fun x : EuclideanSpace ℝ (Fin 3) => (2 / ‖x‖ - r0 / ‖x‖ ^ 2) • x) x :=
    rfl
  rw [hfun]
  refine continuous_if_le continuous_norm continuous_const ?_ ?_ ?_
  · exact (continuous_id.const_smul (1 / r0 : ℝ)).continuousOn
  · have hscalar : ContinuousOn
        (fun x : EuclideanSpace ℝ (Fin 3) => 2 / ‖x‖ - r0 / ‖x‖ ^ 2)
        {x : EuclideanSpace ℝ (Fin 3) | r0 ≤ ‖x‖} := by
      refine ContinuousOn.sub ?_ ?_
      · exact ContinuousOn.div continuousOn_const continuous_norm.continuousOn
          (fun x hx => ne_of_gt (lt_of_lt_of_le hr0 hx))
      · exact ContinuousOn.div continuousOn_const
          ((continuous_norm.pow 2).continuousOn)
          (fun x hx => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hr0 hx)))
    exact hscalar.smul continuousOn_id
  · intro x hx
    have hscalar : 2 / ‖x‖ - r0 / ‖x‖ ^ 2 = 1 / r0 := by
      rw [hx]
      field_simp [hr0.ne']
      ring
    rw [hscalar]

/-- Pillar 1 norm identity in dimension three: for `r0 > 0` and every
`x : ℝ³`, `‖radial r0 x‖ = phi r0 ‖x‖`. This proves that the radial map
scales the norm by the scalar profile only; it does not prove a bijection or
a `C¹` diffeomorphism onto the ball of radius `2`. -/
theorem norm_radial (r0 : ℝ) (hr0 : 0 < r0) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖radial r0 x‖ = phi r0 ‖x‖ := by
  rw [radial_eq_phi_smul r0 hr0 x, norm_smul, Real.norm_eq_abs]
  by_cases hx : ‖x‖ = 0
  · have hx0 : x = 0 := norm_eq_zero.mp hx
    subst hx0
    simp [phi, hr0.le]
  · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    rw [abs_div, abs_of_nonneg (phi_nonneg r0 hr0 (norm_nonneg x)), abs_of_pos hxpos]
    field_simp [hx]

/-- Pillar 1 ball inclusion in dimension three: for `r0 > 0` the radial map
sends every point of `ℝ³` into the open ball of radius `2`. This proves the
forward range bound only; it does not prove surjectivity onto the ball or
construct a continuous inverse map in dimension three. -/
theorem norm_radial_lt_two (r0 : ℝ) (hr0 : 0 < r0) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖radial r0 x‖ < 2 := by
  rw [norm_radial r0 hr0 x]
  exact phi_lt_two r0 hr0 (norm_nonneg x)

/-! ## Pillar 2 — Positive-definite Gram forms and congruence over `ℝ` -/

/-- Pillar 2 Hermitian symmetry of a Gram matrix: for every real `n × n`
matrix `L`, the Gram form `L * Lᵀ` is Hermitian (symmetric). This proves the
symmetry component only; positive-definiteness is proved separately under an
invertibility hypothesis. -/
theorem gram_isHermitian (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) :
    (L * Lᵀ).IsHermitian := by
  simpa using Matrix.isHermitian_mul_conjTranspose_self L

/-- Pillar 2 Gram quadratic form identity: for every real `n × n` matrix `L`
and vector `x`, `xᵀ (L Lᵀ) x = (Lᵀ x)ᵀ (Lᵀ x)`. This proves the algebraic
expansion only; positivity follows when `Lᵀ x` is nonzero. -/
theorem gram_dotProduct (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    x ⬝ᵥ ((L * Lᵀ) *ᵥ x) = (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Pillar 2 injectivity on vectors: for a real `n × n` matrix `L` with
nonzero determinant and any nonzero `x`, `Lᵀ *ᵥ x` is nonzero. This is a
supporting linear-algebra fact for positive-definiteness; it does not itself
assert positive-definiteness. -/
theorem transpose_mulVec_ne_zero (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ)
    (hL : L.det ≠ 0) {x : Fin n → ℝ} (hx : x ≠ 0) : Lᵀ *ᵥ x ≠ 0 := by
  intro h
  have hdet : Lᵀ.det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := Lᵀ)).mp ⟨x, hx, h⟩
  rw [Matrix.det_transpose] at hdet
  exact hL hdet

/-- Pillar 2 positive-definiteness of a Gram form: for a real `n × n` matrix
`L` with nonzero determinant, `L * Lᵀ` is positive definite in the Mathlib
sense (`Matrix.PosDef`), in arbitrary finite dimension `n`. This proves
positive-definiteness of full-rank Gram forms only; it does not treat a
Log-Cholesky parameterization, a manifold metric or a Jacobian pushforward. -/
theorem gram_posDef (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) (hL : L.det ≠ 0) :
    (L * Lᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · simpa using Matrix.isHermitian_mul_conjTranspose_self L
  · intro x hx
    have hstar : star x = x := by
      funext i
      simp
    rw [hstar, gram_dotProduct]
    have hne : Lᵀ *ᵥ x ≠ 0 := transpose_mulVec_ne_zero n L hL hx
    have hnonneg : 0 ≤ (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) := by
      rw [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg ((Lᵀ *ᵥ x) i)
    have hne0 : (Lᵀ *ᵥ x) ⬝ᵥ (Lᵀ *ᵥ x) ≠ 0 :=
      fun h => hne (dotProduct_self_eq_zero.mp h)
    exact lt_of_le_of_ne hnonneg (Ne.symm hne0)

/-- Pillar 2 congruence closure: for real `n × n` matrices `J` and `L`,
`J (L Lᵀ) Jᵀ = (J L) (J L)ᵀ`. This proves the algebraic Gram-congruence
identity only; positive-definiteness of the right side requires invertibility
of `J` and `L`, proved in the following theorem. -/
theorem congruence_gram (n : ℕ) (J L : Matrix (Fin n) (Fin n) ℝ) :
    J * (L * Lᵀ) * Jᵀ = (J * L) * (J * L)ᵀ := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Pillar 2 positive-definiteness preservation under congruence: for any real
positive-definite `n × n` matrix `Σ` and any real `n × n` matrix `J` with
nonzero determinant, `J Σ Jᵀ` is positive definite, in arbitrary finite
dimension `n`. This proves congruence preservation only; it does not prove
the Log-Cholesky parameterization or any geometric Jacobian identity. -/
theorem congruence_posDef (n : ℕ) (J S : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det ≠ 0) (hS : S.PosDef) : (J * S * Jᵀ).PosDef := by
  have hJunit : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).mpr (isUnit_iff_ne_zero.mpr hJ)
  have hinj : Function.Injective J.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hJunit
  have h := hS.mul_mul_conjTranspose_same (B := J) hinj
  simpa using h

/-- Pillar 2 covariance pushforward form: for real `n × n` matrices `J` and `L`
with nonzero determinants, the congruent Gram matrix `J (L Lᵀ) Jᵀ` is positive
definite. This proves the pushforward of a full-rank Gram form only; it does
not identify a particular geometric Jacobian or formalize a covariance field. -/
theorem congruence_gram_posDef (n : ℕ) (J L : Matrix (Fin n) (Fin n) ℝ)
    (hJ : J.det ≠ 0) (hL : L.det ≠ 0) :
    (J * (L * Lᵀ) * Jᵀ).PosDef := by
  rw [congruence_gram]
  exact gram_posDef n (J * L) (by rw [Matrix.det_mul]; exact mul_ne_zero hJ hL)

/-! ## Pillar 3 — Cayley unitarity over `ℝ` -/

/-- The real matrix Cayley operator `U(dt) = (1 - (dt / 2) • A)⁻¹ * (1 + (dt / 2) • A)`
for a real `n × n` matrix `A`. It is a definition, not a theorem; the matrix
inverse is total, and the theorems below prove that the first factor is
invertible when `A` is skew-symmetric. -/
def cayleyU (n : ℕ) (dt : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - (dt / 2) • A)⁻¹ * (1 + (dt / 2) • A)

/-- Pillar 3 skew quadratic form: for a real `n × n` matrix `A` with
`Aᵀ = -A` and every `v : ℝⁿ`, `vᵀ (A v) = 0`. This proves the defining
quadratic-form property of a skew-symmetric matrix only; it does not assert
invertibility of any Cayley factor. -/
theorem skew_dotProduct_mulVec_self (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ = -A) (v : Fin n → ℝ) : v ⬝ᵥ (A *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (A *ᵥ v) = (Aᵀ *ᵥ v) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : (Aᵀ *ᵥ v) ⬝ᵥ v = -(v ⬝ᵥ (A *ᵥ v)) := by
    rw [hA, Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith

/-- Pillar 3 adjoint of the Cayley denominator: for a real `n × n` matrix `A`
with `Aᵀ = -A` and any real `dt`, `(1 - (dt / 2) • A)ᵀ = 1 + (dt / 2) • A`.
This proves the transpose relation only; it does not by itself prove
invertibility. -/
theorem transpose_one_sub_smul_skew (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (1 - (dt / 2) • A)ᵀ = 1 + (dt / 2) • A := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hA, smul_neg,
    sub_neg_eq_add]

/-- Pillar 3 invertibility of the Cayley denominator: for a real `n × n`
matrix `A` with `Aᵀ = -A` and every real `dt`, `1 - (dt / 2) • A` has nonzero
determinant and hence is invertible. This discharges the invertibility
hypothesis left open by the core-only layer; it proves invertibility only, not
unitarity of the Cayley map. -/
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

/-- Pillar 3 invertibility of the Cayley numerator: for a real `n × n` matrix
`A` with `Aᵀ = -A` and every real `dt`, `1 + (dt / 2) • A` has nonzero
determinant. This is obtained from the denominator's transpose relation; it
proves invertibility only, not unitarity of the Cayley map. -/
theorem one_add_smul_skew_det_ne_zero (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (1 + (dt / 2) • A).det ≠ 0 := by
  have h := one_sub_smul_skew_det_ne_zero n dt A hA
  rw [← transpose_one_sub_smul_skew n dt A hA, Matrix.det_transpose]
  exact h

/-- Pillar 3 Cayley unitarity, left-inverse form: for a real `n × n` matrix
`A` with `Aᵀ = -A` and every real `dt`, the Cayley operator satisfies
`U(dt)ᵀ * U(dt) = 1` in arbitrary finite dimension `n`. This proves orthogonality
of the Cayley step only; it does not formalize a 32-dimensional flow, a
port-Hamiltonian term, or finite-precision drift. -/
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

/-- Pillar 3 Cayley orthogonality, right-inverse form: for a real `n × n`
matrix `A` with `Aᵀ = -A` and every real `dt`, `U(dt) * U(dt)ᵀ = 1`. This
proves the complementary orthogonality identity only; it does not formalize
any measure-preservation claim or multi-step composition. -/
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

/-- Pillar 3 Cayley inverse equals transpose: for a real `n × n` matrix `A`
with `Aᵀ = -A` and every real `dt`, `U(dt)⁻¹ = U(dt)ᵀ`. This discharges the
explicit inverse needed for the Cayley step; it does not prove any statement
about products of several steps or floating-point behaviour. -/
theorem cayley_inv_eq_transpose (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    (cayleyU n dt A)⁻¹ = (cayleyU n dt A)ᵀ :=
  Matrix.inv_eq_left_inv (cayley_transpose_mul_self n dt A hA)

/-- Pillar 3 vector norm preservation: for a real `n × n` matrix `A` with
`Aᵀ = -A`, every real `dt` and every `v : ℝⁿ`, the Cayley step preserves the
quadratic form `vᵀ v`: `(U v)ᵀ (U v) = vᵀ v`. This proves preservation of the
algebraic quadratic form only; it does not formalize a 32-dimensional product
manifold flow or a finite-precision drift measurement. -/
theorem cayley_dotProduct_preserved (n : ℕ) (dt : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) (v : Fin n → ℝ) :
    (cayleyU n dt A *ᵥ v) ⬝ᵥ (cayleyU n dt A *ᵥ v) = v ⬝ᵥ v := by
  have h1 : (cayleyU n dt A *ᵥ v) ⬝ᵥ (cayleyU n dt A *ᵥ v) =
      ((cayleyU n dt A)ᵀ *ᵥ (cayleyU n dt A *ᵥ v)) ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h1, Matrix.mulVec_mulVec, cayley_transpose_mul_self n dt A hA, Matrix.one_mulVec]

/-! ## Pillar 4 — Hyperboloid invariant in arbitrary dimension -/

/-- The Minkowski quadratic form on `ℝ × ℝⁿ`, written in the split
coordinates `(x₀, xₛ)` as `-x₀² + ∑ i, xₛ(i)²`. It is a definition, not a
theorem. -/
def minkowskiNormSq {n : ℕ} (x : ℝ × (Fin n → ℝ)) : ℝ :=
  -(x.1 ^ 2) + ∑ i, (x.2 i) ^ 2

/-- Pillar 4 hyperboloid level identity in arbitrary finite dimension: for
`x₀, K : ℝ` and `xₛ : Fin n → ℝ`, `x₀² = ∑ i, xₛ(i)² + K` implies
`-x₀² + ∑ i, xₛ(i)² = -K`. This proves the algebraic level identity for every
finite `n` only; it does not construct the manifold, a hyperbolic distance or
entailment cones. -/
theorem hyperboloid_invariant_fin (n : ℕ) (x0 K : ℝ) (xs : Fin n → ℝ)
    (h : x0 ^ 2 = (∑ i, (xs i) ^ 2) + K) :
    -(x0 ^ 2) + (∑ i, (xs i) ^ 2) = -K := by
  linarith

/-- Pillar 4 hyperboloid level equivalence in arbitrary finite dimension: for
`x₀, K : ℝ` and `xₛ : Fin n → ℝ`, the Minkowski level equation
`-x₀² + ∑ i, xₛ(i)² = -K` is equivalent to `x₀² = ∑ i, xₛ(i)² + K`. This
proves the equivalence of the two algebraic forms only; it does not prove
existence of points on the level set or any Lorentz geometry. -/
theorem hyperboloid_level_iff_fin (n : ℕ) (x0 K : ℝ) (xs : Fin n → ℝ) :
    -(x0 ^ 2) + (∑ i, (xs i) ^ 2) = -K ↔
      x0 ^ 2 = (∑ i, (xs i) ^ 2) + K := by
  constructor <;> intro h <;> linarith

/-- The linear Minkowski form on `(x₀, x₁, x₂, …, x_{n+1})`, expressed as
`-x₀² + x₁² + ∑ i, rest(i)²`. It is used to state boost invariance of the
hyperboloid quadratic form in arbitrary spatial dimension `n + 1`. It is a
definition, not a theorem. -/
def boostForm {n : ℕ} (p : ℝ × ℝ × (Fin n → ℝ)) : ℝ :=
  -(p.1 ^ 2) + p.2.1 ^ 2 + ∑ i, (p.2.2 i) ^ 2

/-- A Lorentz boost of rapidity `t` on `(x₀, x₁, rest)`: it mixes the time
coordinate `x₀` with the first spatial coordinate `x₁` by `cosh t` and
`sinh t`, leaving the remaining `n` spatial coordinates fixed. It is a
definition, not a theorem. -/
def lorentzBoost {n : ℕ} (t : ℝ) (x0 x1 : ℝ) (rest : Fin n → ℝ) :
    ℝ × ℝ × (Fin n → ℝ) :=
  (Real.cosh t * x0 + Real.sinh t * x1,
   Real.sinh t * x0 + Real.cosh t * x1,
   rest)

/-- Pillar 4 Lorentz boost invariance in arbitrary spatial dimension: for
`n : ℕ`, rapidity `t : ℝ`, coordinates `x₀, x₁ : ℝ` and `rest : Fin n → ℝ`,
the Minkowski quadratic form is unchanged by the boost applied to `(x₀, x₁)`:
`boostForm (lorentzBoost t x0 x1 rest) = boostForm (x0, x1, rest)`. This
proves invariance under a single boost along one spatial axis in arbitrary
dimension only; it does not prove the full Lorentz group action, transitivity,
hyperbolic distance or entailment-cone geometry. -/
theorem lorentz_boost_invariant (n : ℕ) (t x0 x1 : ℝ) (rest : Fin n → ℝ) :
    boostForm (lorentzBoost t x0 x1 rest) = boostForm (x0, x1, rest) := by
  simp only [boostForm, lorentzBoost]
  have h := Real.cosh_sq_sub_sinh_sq t
  nlinarith [h]

/-! ## Pillar 5 — Projective horizon ratio and general frustum factorization over `ℝ` -/

/-- Pinhole vertical projection over `ℝ`: a point at height `Y` and depth `Z`
maps to the image row `cy + f * Y / Z`, where `f` is the focal length and
`cy` is the principal row (the horizon row for a level camera). It is a
definition, not a theorem. -/
def projectV (f cy Y Z : ℝ) : ℝ := cy + f * Y / Z

/-- Pillar 5 horizon-ratio identity over `ℝ`: for a level pinhole camera with
nonzero focal length `f`, nonzero height `Y` and nonzero depths `Z₁, Z₂`, the
depth ratio equals the ratio of vertical offsets from the horizon row (with
the points crossed): `Z₁ / Z₂ = (v₂ - cy) / (v₁ - cy)`. This proves the scalar
real horizon-ratio identity only; it does not formalize camera rotation, lens
distortion, vanishing points or the multi-point projective scaffold. -/
theorem horizon_ratio_depth_real (f cy Y Z1 Z2 : ℝ)
    (hf : f ≠ 0) (hY : Y ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) :
    Z1 / Z2 = (projectV f cy Y Z2 - cy) / (projectV f cy Y Z1 - cy) := by
  have hoff : ∀ Z : ℝ, projectV f cy Y Z - cy = f * Y / Z := by
    intro Z
    unfold projectV
    ring
  rw [hoff Z1, hoff Z2]
  field_simp [hf, hY, hZ1, hZ2]

/-- Pillar 5 horizon-ratio offset form over `ℝ`: under the same hypotheses as
`horizon_ratio_depth_real`, `(v₁ - cy) / (v₂ - cy) = Z₂ / Z₁`. This proves the
reciprocal scalar offset ratio only; it does not prove any multi-point or
distorted-camera statement. -/
theorem horizon_offset_ratio_real (f cy Y Z1 Z2 : ℝ)
    (hf : f ≠ 0) (hY : Y ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) :
    (projectV f cy Y Z1 - cy) / (projectV f cy Y Z2 - cy) = Z2 / Z1 := by
  have hoff : ∀ Z : ℝ, projectV f cy Y Z - cy = f * Y / Z := by
    intro Z
    unfold projectV
    ring
  rw [hoff Z1, hoff Z2]
  field_simp [hf, hY, hZ1, hZ2]

/-- Pillar 5 horizon-ratio invariance under a vertical affine image map over
`ℝ`: for `v ↦ a · v + s` with `a ≠ 0` (a vertical crop, rescale or shift), the
ratio formed from the transformed rows and shifted horizon row is unchanged
and still equals `Z₂ / Z₁`. This proves scalar affine vertical invariance only;
it does not formalize non-affine lens warps, vanishing points or visibility
equivalence. -/
theorem horizon_ratio_crop_shift_invariant_real (f cy Y Z1 Z2 a s : ℝ)
    (hf : f ≠ 0) (hY : Y ≠ 0) (hZ1 : Z1 ≠ 0) (hZ2 : Z2 ≠ 0) (ha : a ≠ 0) :
    ((a * projectV f cy Y Z1 + s) - (a * cy + s)) /
      ((a * projectV f cy Y Z2 + s) - (a * cy + s)) = Z2 / Z1 := by
  have hoff : ∀ Z : ℝ, projectV f cy Y Z - cy = f * Y / Z := by
    intro Z
    unfold projectV
    ring
  have hshift : ∀ Z : ℝ,
      (a * projectV f cy Y Z + s) - (a * cy + s) = a * (f * Y / Z) := by
    intro Z
    rw [← hoff Z]
    ring
  rw [hshift Z1, hshift Z2]
  field_simp [hf, hY, hZ1, hZ2, ha]

/-- The master pinhole intrinsic matrix over `ℝ`, stored as a `3 × 3` real
matrix: `[[f, 0, cx], [0, f, cy], [0, 0, 1]]`. It is a definition, not a
theorem. -/
def kMaster (f cx cy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![f, 0, cx; 0, f, cy; 0, 0, 1]

/-- The shifted-crop operator over `ℝ` on homogeneous image vectors:
`p ↦ (s · p_x - ox, s · p_y - oy, 1)`, i.e. scale by `s` then translate by
`(-ox, -oy)`. It is a definition, not a theorem. -/
def sCrop (s ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s, 0, -ox; 0, s, -oy; 0, 0, 1]

/-- The shifted-crop ROI intrinsic matrix over `ℝ`: scaled focal length
`s · f` and shifted principal coordinates `s · cx - ox`, `s · cy - oy`. It is
a definition, not a theorem. -/
def kRoi (f cx cy s ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s * f, 0, s * cx - ox; 0, s * f, s * cy - oy; 0, 0, 1]

/-- Pillar 5 shifted-crop intrinsic factorization over `ℝ`: for all real
algorithm parameters, `K_roi = S_crop * K_master` as `3 × 3` real matrices.
This proves the shifted-crop factorization only; it does not cover independent
skew or anisotropic ROI intrinsics, which are handled by the affine
generalization below. -/
theorem kRoi_eq_sCrop_mul_kMaster (f cx cy s ox oy : ℝ) :
    kRoi f cx cy s ox oy = sCrop s ox oy * kMaster f cx cy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kRoi, sCrop, kMaster, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- Pillar 5 shifted-crop frustum equivalence over `ℝ`: for every real
`3 × 3` matrix `R` and all real camera and crop parameters,
`K_roi * R = S_crop * (K_master * R)`. This proves the exact matrix identity
over `ℝ` for the shifted-crop case only; it does not prove ray-cone or
visibility equivalence or treat lens distortion. -/
theorem frustum_crop_equivalence_real (R : Matrix (Fin 3) (Fin 3) ℝ)
    (f cx cy s ox oy : ℝ) :
    kRoi f cx cy s ox oy * R = sCrop s ox oy * (kMaster f cx cy * R) := by
  rw [kRoi_eq_sCrop_mul_kMaster f cx cy s ox oy, Matrix.mul_assoc]

/-- A general affine image-crop operator over `ℝ` on homogeneous vectors,
allowing anisotropic scaling `a, d`, skew `b, c` and translation `ox, oy`:
`[[a, b, ox], [c, d, oy], [0, 0, 1]]`. It is a definition, not a theorem. -/
def affineCrop (a b c d ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a, b, ox; c, d, oy; 0, 0, 1]

/-- The ROI intrinsic matrix over `ℝ` induced by a general affine crop:
`S_affine * K_master` expanded entrywise. It allows independent skew,
anisotropic scaling and translation, beyond the shifted-crop special case.
It is a definition, not a theorem. -/
def kRoiAffine (f cx cy a b c d ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a * f, b * f, a * cx + b * cy + ox;
     c * f, d * f, c * cx + d * cy + oy;
     0, 0, 1]

/-- Pillar 5 general affine-crop intrinsic factorization over `ℝ`: for all
real parameters, `K_roi_affine = affineCrop * K_master` as `3 × 3` real
matrices. This proves the factorization for arbitrary affine image transforms
(including skew and anisotropic scaling) only; it does not prove that the map
is a physical camera rigid motion or that it preserves rays without an extra
invertibility condition. -/
theorem kRoiAffine_eq_affineCrop_mul_kMaster (f cx cy a b c d ox oy : ℝ) :
    kRoiAffine f cx cy a b c d ox oy =
      affineCrop a b c d ox oy * kMaster f cx cy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kRoiAffine, affineCrop, kMaster, Matrix.mul_apply, Fin.sum_univ_three]

/-- Pillar 5 general affine frustum factorization over `ℝ`: for every real
`3 × 3` matrix `R` and all real camera and affine-crop parameters,
`K_roi_affine * R = affineCrop * (K_master * R)`. This proves the general
algebraic matrix identity for arbitrary affine crops only; it does not prove a
geometric ray-cone equivalence, handle lens distortion, or assume a rotation
constraint on `R`. -/
theorem frustum_affine_equivalence (R : Matrix (Fin 3) (Fin 3) ℝ)
    (f cx cy a b c d ox oy : ℝ) :
    kRoiAffine f cx cy a b c d ox oy * R =
      affineCrop a b c d ox oy * (kMaster f cx cy * R) := by
  rw [kRoiAffine_eq_affineCrop_mul_kMaster f cx cy a b c d ox oy, Matrix.mul_assoc]

/-- Pillar 5 determinant of the general affine crop: over `ℝ`, the `3 × 3`
matrix `affineCrop a b c d ox oy` has determinant `a * d - b * c`. This proves
the determinant formula only; it does not prove that every such transform is a
physical camera crop or classify its geometric action. -/
theorem det_affineCrop (a b c d ox oy : ℝ) :
    (affineCrop a b c d ox oy).det = a * d - b * c := by
  simp [affineCrop, Matrix.det_fin_three]

/-- Pillar 5 invertibility criterion for the general affine crop: if
`a * d - b * c ≠ 0`, then `affineCrop a b c d ox oy` has nonzero determinant
and is invertible. This proves the algebraic invertibility criterion only; it
does not prove any ray-visibility equivalence or physical calibration claim. -/
theorem affineCrop_det_ne_zero {a b c d ox oy : ℝ} (h : a * d - b * c ≠ 0) :
    (affineCrop a b c d ox oy).det ≠ 0 := by
  rw [det_affineCrop]
  exact h

end RiemannWorldMathlib
