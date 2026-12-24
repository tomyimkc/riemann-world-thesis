import Mathlib

/-!
# Riemann-World — ideal pinhole frustum and shift-lens identities over `ℝ`

Author of record: Kin Cheong Yim (嚴健鏘), Independent Researcher, Hong Kong.
ORCID: 0009-0005-9520-0033. Release v1.0.0 (authoring date 2026-12-24).

This module is self-contained: it imports only Mathlib and does not import any
sibling module. Its scope is the **ideal continuous pinhole camera** over `ℝ`:
no lens distortion, no resampling, no discretisation, and no occlusion or
visibility ordering. All statements are algebraic or elementary real-analytic
identities for the ideal camera model.

Every theorem carries a doc comment stating what it proves and what it does
not prove. In particular, none of the results establishes ray-cone
equivalence, visibility or occlusion ordering, physical calibration, or
behaviour under resampling or lens distortion.
-/

noncomputable section

open Matrix

namespace RiemannWorldFrustum

/-! ## Part 1 — Rotation constraint and depth invariance -/

/-- A `3 × 3` real matrix is a rotation if it is orthogonal
(`Rᵀ * R = 1`) and orientation-preserving (`R.det = 1`). This predicate
records the rigid-camera rotation constraint only; it makes no claim about
physical calibration, noise or lens distortion. -/
def IsRotation (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  R.transpose * R = 1 ∧ R.det = 1

/-- General pinhole intrinsic matrix over `ℝ` with focal lengths `fx, fy`
and principal point `(cx, cy)`: `[[fx, 0, cx], [0, fy, cy], [0, 0, 1]]`.
It is a definition, not a theorem; it assumes an ideal distortion-free
continuous pinhole camera. -/
def kIntrinsics (fx fy cx cy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![fx, 0, cx; 0, fy, cy; 0, 0, 1]

/-- The square-pixel master intrinsic matrix over `ℝ`:
`[[f, 0, cx], [0, f, cy], [0, 0, 1]]`. It is a definition, not a theorem. -/
def kMaster (f cx cy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  kIntrinsics f f cx cy

/-- The shifted-crop operator over `ℝ` on homogeneous image vectors:
`p ↦ (s · p_x - ox, s · p_y - oy, p_z)`. It is a definition, not a theorem. -/
def sCrop (s ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![s, 0, -ox; 0, s, -oy; 0, 0, 1]

/-- The shifted-crop ROI intrinsic matrix over `ℝ`: focal length `s · f`
and principal coordinates `s · cx - ox`, `s · cy - oy`. It is a
definition, not a theorem. -/
def kRoi (f cx cy s ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  kIntrinsics (s * f) (s * f) (s * cx - ox) (s * cy - oy)

/-- Explicit inverse of `kIntrinsics fx fy cx cy` as a matrix expression:
`[[1/fx, 0, -cx/fx], [0, 1/fy, -cy/fy], [0, 0, 1]]`. It is a definition,
not a theorem; equality with the matrix inverse requires nonzero focal
lengths. -/
def kIntrinsicsInv (fx fy cx cy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / fx, 0, -cx / fx; 0, 1 / fy, -cy / fy; 0, 0, 1]

/-- Explicit inverse of the shifted-crop matrix `sCrop s ox oy`:
`[[1/s, 0, ox/s], [0, 1/s, oy/s], [0, 0, 1]]`. It is a definition, not a
theorem; equality with the matrix inverse requires `s ≠ 0`. -/
def sCropInv (s ox oy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / s, 0, ox / s; 0, 1 / s, oy / s; 0, 0, 1]

/-- The matching master-image pixel of a ROI pixel under a shifted crop:
`p_master = S_crop⁻¹ *ᵥ p_roi`. It is a definition, not a theorem; it is
the inverse image under the forward crop map `p_roi = S_crop *ᵥ p_master`. -/
def matchingMasterPixel (s ox oy : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  sCropInv s ox oy *ᵥ p

/-- The pinhole back-projected camera-frame ray direction of a homogeneous
pixel `p`: `K⁻¹ *ᵥ p`. It is a definition, not a theorem; it represents a
ray direction projectively and does not normalise the vector. -/
def pixelRay (K : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  K⁻¹ *ᵥ p

/-- The determinant of the general pinhole intrinsic matrix is
`fx * fy`. Proves the algebraic determinant formula only; it does not
establish physical calibration or invertibility of any particular camera. -/
theorem det_kIntrinsics (fx fy cx cy : ℝ) :
    (kIntrinsics fx fy cx cy).det = fx * fy := by
  simp [kIntrinsics, Matrix.det_fin_three]

/-- Shifting a world vector by a crop acts on the third (depth) row of the
intrinsic matrix trivially: for every vector `X`, the third coordinate of
`kIntrinsics fx fy cx cy *ᵥ X` equals `X 2`. Proves this ideal algebraic
row identity only; it does not treat lens distortion or resampling. -/
theorem kIntrinsics_depth_row (fx fy cx cy : ℝ) (X : Fin 3 → ℝ) :
    (kIntrinsics fx fy cx cy *ᵥ X) 2 = X 2 := by
  simp [kIntrinsics, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The master intrinsic matrix preserves the camera-frame depth coordinate:
`(kMaster f cx cy *ᵥ X) 2 = X 2`. Proves the ideal algebraic row identity
only. -/
theorem kMaster_depth_row (f cx cy : ℝ) (X : Fin 3 → ℝ) :
    (kMaster f cx cy *ᵥ X) 2 = X 2 := by
  simpa [kMaster] using kIntrinsics_depth_row f f cx cy X

/-- The ROI intrinsic matrix also preserves the camera-frame depth
coordinate: `(kRoi f cx cy s ox oy *ᵥ X) 2 = X 2`. Proves the ideal
algebraic row identity only; it does not claim ray-cone or visibility
equivalence. -/
theorem kRoi_depth_row (f cx cy s ox oy : ℝ) (X : Fin 3 → ℝ) :
    (kRoi f cx cy s ox oy *ᵥ X) 2 = X 2 := by
  simpa [kRoi] using
    kIntrinsics_depth_row (s * f) (s * f) (s * cx - ox) (s * cy - oy) X

/-- Shifted-crop intrinsic factorization over `ℝ`:
`K_roi = S_crop * K_master` as `3 × 3` real matrices. Proves the exact
algebraic factorization for shifted crops only; it does not cover lens
distortion, resampling or physical calibration. -/
theorem kRoi_eq_sCrop_mul_kMaster (f cx cy s ox oy : ℝ) :
    kRoi f cx cy s ox oy = sCrop s ox oy * kMaster f cx cy := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kRoi, kIntrinsics, sCrop, kMaster, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- For a rotation matrix `R` (`Rᵀ * R = 1`, `R.det = 1`), a world point
`Xw` under camera pose `(R, t)` has the same camera-frame depth after
projection through master intrinsics and through shifted-crop ROI intrinsics,
and both equal the third coordinate of the camera-frame point
`R *ᵥ Xw + t`. This proves an algebraic row identity for the ideal pinhole
model only; it does not prove ray-cone equivalence, occlusion ordering,
physical calibration, or behaviour under resampling or lens distortion. -/
theorem depth_invariant_under_roi
    (R : Matrix (Fin 3) (Fin 3) ℝ) (_hR : IsRotation R)
    (f cx cy s ox oy : ℝ) (Xw t : Fin 3 → ℝ) :
    (kRoi f cx cy s ox oy *ᵥ (R *ᵥ Xw + t)) 2 =
        (kMaster f cx cy *ᵥ (R *ᵥ Xw + t)) 2 ∧
      (kRoi f cx cy s ox oy *ᵥ (R *ᵥ Xw + t)) 2 = (R *ᵥ Xw + t) 2 := by
  constructor
  · rw [kRoi_depth_row, kMaster_depth_row]
  · rw [kRoi_depth_row]

/-- For a rotation matrix `R`, the transpose is a left inverse on vectors:
`Rᵀ *ᵥ (R *ᵥ v) = v`. Proves this orthogonality consequence only; it is not
a physical calibration statement. -/
theorem IsRotation.transpose_mulVec (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : IsRotation R) (v : Fin 3 → ℝ) :
    R.transpose *ᵥ (R *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hR.1, Matrix.one_mulVec]

/-- The explicit expression `kIntrinsicsInv` is a right inverse of
`kIntrinsics` when both focal lengths are nonzero:
`kIntrinsics * kIntrinsicsInv = 1`. Proves the algebraic matrix identity
only; it does not assert physical calibration. -/
theorem kIntrinsics_mul_kIntrinsicsInv (fx fy cx cy : ℝ)
    (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    kIntrinsics fx fy cx cy * kIntrinsicsInv fx fy cx cy = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kIntrinsics, kIntrinsicsInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hfx, hfy] <;> ring

/-- When both focal lengths are nonzero, the nonsingular matrix inverse of
`kIntrinsics fx fy cx cy` equals `kIntrinsicsInv fx fy cx cy`. Proves the
algebraic inverse identity only. -/
theorem inv_kIntrinsics (fx fy cx cy : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    (kIntrinsics fx fy cx cy)⁻¹ = kIntrinsicsInv fx fy cx cy := by
  have hunit : IsUnit (kIntrinsics fx fy cx cy).det := by
    rw [det_kIntrinsics]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hfx hfy)
  calc
    (kIntrinsics fx fy cx cy)⁻¹
        = (kIntrinsics fx fy cx cy)⁻¹ * 1 := by rw [Matrix.mul_one]
    _ = (kIntrinsics fx fy cx cy)⁻¹ *
          (kIntrinsics fx fy cx cy * kIntrinsicsInv fx fy cx cy) := by
          rw [kIntrinsics_mul_kIntrinsicsInv fx fy cx cy hfx hfy]
    _ = kIntrinsicsInv fx fy cx cy :=
          Matrix.nonsing_inv_mul_cancel_left
            (kIntrinsics fx fy cx cy) (kIntrinsicsInv fx fy cx cy) hunit

/-- The explicit expression `sCropInv` is a right inverse of `sCrop` when
`s ≠ 0`: `sCrop * sCropInv = 1`. Proves the algebraic matrix identity
only; it does not assert physical calibration or resampling behaviour. -/
theorem sCrop_mul_sCropInv (s ox oy : ℝ) (hs : s ≠ 0) :
    sCrop s ox oy * sCropInv s ox oy = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sCrop, sCropInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hs] <;> ring

/-- When `s ≠ 0`, the nonsingular matrix inverse of `sCrop s ox oy` equals
`sCropInv s ox oy`. Proves the algebraic inverse identity only. -/
theorem inv_sCrop (s ox oy : ℝ) (hs : s ≠ 0) :
    (sCrop s ox oy)⁻¹ = sCropInv s ox oy := by
  have hunit : IsUnit (sCrop s ox oy).det := by
    have hdet : (sCrop s ox oy).det = s ^ 2 := by
      simp [sCrop, Matrix.det_fin_three]
      ring
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hs)
  calc
    (sCrop s ox oy)⁻¹ = (sCrop s ox oy)⁻¹ * 1 := by rw [Matrix.mul_one]
    _ = (sCrop s ox oy)⁻¹ * (sCrop s ox oy * sCropInv s ox oy) := by
          rw [sCrop_mul_sCropInv s ox oy hs]
    _ = sCropInv s ox oy :=
          Matrix.nonsing_inv_mul_cancel_left
            (sCrop s ox oy) (sCropInv s ox oy) hunit

/-- The inverse of the ROI intrinsic matrix factors as the master inverse
followed by the crop inverse:
`kIntrinsicsInv (s f) (s f) (s cx - ox) (s cy - oy)
  = kIntrinsicsInv f f cx cy * sCropInv s ox oy`
when `f ≠ 0` and `s ≠ 0`. Proves the algebraic inverse factorization only;
it does not claim ray-cone equivalence or physical calibration. -/
theorem kIntrinsicsInv_kRoi_eq (f cx cy s ox oy : ℝ)
    (hf : f ≠ 0) (hs : s ≠ 0) :
    kIntrinsicsInv (s * f) (s * f) (s * cx - ox) (s * cy - oy) =
      kIntrinsicsInv f f cx cy * sCropInv s ox oy := by
  have hsf : s * f ≠ 0 := mul_ne_zero hs hf
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kIntrinsicsInv, sCropInv, Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp [hf, hs, hsf] <;> ring

/-- ROI-to-master pixel-ray correspondence for the collinear shifted crop:
for every homogeneous ROI pixel `p`, its ROI back-projected camera-frame ray
equals the master back-projected ray of the matching sub-rectangle pixel
`matchingMasterPixel s ox oy p`, provided `f ≠ 0` and `s ≠ 0`. Proves the
algebraic equality of homogeneous camera-frame ray directions only; it does
not prove ray-cone or visibility equivalence, occlusion ordering, or
behaviour under resampling or lens distortion. -/
theorem roi_ray_eq_master_subrect_ray
    (f cx cy s ox oy : ℝ) (hf : f ≠ 0) (hs : s ≠ 0) (p : Fin 3 → ℝ) :
    kIntrinsicsInv (s * f) (s * f) (s * cx - ox) (s * cy - oy) *ᵥ p =
      kIntrinsicsInv f f cx cy *ᵥ (matchingMasterPixel s ox oy p) := by
  unfold matchingMasterPixel
  rw [kIntrinsicsInv_kRoi_eq f cx cy s ox oy hf hs, Matrix.mulVec_mulVec]

/-- Direct `pixelRay` form of the ROI-to-master pixel-ray correspondence:
using the matrix inverses `kRoi⁻¹` and `kMaster⁻¹`, the back-projected ray of
every ROI pixel `p` equals the back-projected master ray of its matching
sub-rectangle pixel `matchingMasterPixel s ox oy p` when `f ≠ 0` and
`s ≠ 0`. Proves the ideal algebraic homogeneous-ray equality only; it does
not prove ray-cone or visibility equivalence, occlusion ordering, physical
calibration, or behaviour under resampling or lens distortion. -/
theorem pixelRay_roi_eq_master_subrect
    (f cx cy s ox oy : ℝ) (hf : f ≠ 0) (hs : s ≠ 0) (p : Fin 3 → ℝ) :
    pixelRay (kRoi f cx cy s ox oy) p =
      pixelRay (kMaster f cx cy) (matchingMasterPixel s ox oy p) := by
  have hsf : s * f ≠ 0 := mul_ne_zero hs hf
  unfold pixelRay kRoi kMaster
  rw [inv_kIntrinsics (s * f) (s * f) (s * cx - ox) (s * cy - oy) hsf hsf,
    inv_kIntrinsics f f cx cy hf hf]
  exact roi_ray_eq_master_subrect_ray f cx cy s ox oy hf hs p

/-- World-direction correspondence for the ROI-to-master pixel rays: applying
the rotation transpose `Rᵀ` to the equal camera-frame rays shows that the ROI
pixel ray and the matching master sub-rectangle pixel ray correspond to the
same world direction, and also records `Rᵀ *ᵥ (R *ᵥ d) = d` for the matching
camera direction `d`. Proves homogeneous direction equality only; it does
not prove ray-cone or visibility equivalence, occlusion ordering, physical
calibration, or behaviour under resampling or lens distortion. -/
theorem roi_world_ray_eq_master_subrect_world_ray
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : IsRotation R)
    (f cx cy s ox oy : ℝ) (hf : f ≠ 0) (hs : s ≠ 0) (p : Fin 3 → ℝ) :
    R.transpose *ᵥ
        (kIntrinsicsInv (s * f) (s * f) (s * cx - ox) (s * cy - oy) *ᵥ p) =
      R.transpose *ᵥ
        (kIntrinsicsInv f f cx cy *ᵥ (matchingMasterPixel s ox oy p)) ∧
      R.transpose *ᵥ
        (R *ᵥ (kIntrinsicsInv f f cx cy *ᵥ
          (matchingMasterPixel s ox oy p))) =
        kIntrinsicsInv f f cx cy *ᵥ (matchingMasterPixel s ox oy p) := by
  constructor
  · rw [roi_ray_eq_master_subrect_ray f cx cy s ox oy hf hs p]
  · exact IsRotation.transpose_mulVec R hR _

/-! ## Part 2 — Shift-lens geometry and the level-sensor condition -/

/-- The world vertical direction as a vector in `ℝ³`: `(0, 1, 0)`. It is a
definition, not a theorem. -/
def verticalDir : Fin 3 → ℝ := ![0, 1, 0]

/-- A world-to-camera pitch rotation about the horizontal `x` axis by angle
`θ`: `[[1, 0, 0], [0, cos θ, -sin θ], [0, sin θ, cos θ]]`. It is a
definition, not a theorem. -/
def pitchRotation (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos θ, -Real.sin θ; 0, Real.sin θ, Real.cos θ]

/-- A world-to-camera yaw rotation about the vertical `y` axis by angle `φ`:
`[[cos φ, 0, sin φ], [0, 1, 0], [-sin φ, 0, cos φ]]`. It is a definition,
not a theorem. -/
def yawRotation (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos φ, 0, Real.sin φ; 0, 1, 0; -Real.sin φ, 0, Real.cos φ]

/-- The sensor plane is level exactly when the world vertical direction has
zero camera-frame depth component: `(R *ᵥ verticalDir) 2 = 0`. This is the
algebraic level-sensor condition for an ideal pinhole camera; it is a
definition, not a physical calibration claim. -/
def IsLevelSensor (R : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (R *ᵥ verticalDir) 2 = 0

/-- The homogeneous image point of a world direction `d` seen through
intrinsics `K` and world-to-camera rotation `R`:
`K *ᵥ (R *ᵥ d)`. When its third coordinate vanishes it is an ideal point at
infinity. It is a definition, not a theorem; it does not model occlusion. -/
def vanishingPoint (K R : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  K *ᵥ (R *ᵥ d)

/-- A homogeneous image point is at infinity when its third coordinate is
zero. It is a definition, not a theorem. -/
def IsAtInfinity (p : Fin 3 → ℝ) : Prop := p 2 = 0

/-- The homogeneous pixel at the image centre `(u₀, v₀)`:
`![u₀, v₀, 1]`. It is a definition, not a theorem. -/
def centerPixel (u0 v0 : ℝ) : Fin 3 → ℝ := ![u0, v0, 1]

/-- The camera-frame ray direction obtained by back-projecting a homogeneous
pixel through intrinsics `K`: `K⁻¹ *ᵥ p`. It is a definition, not a
theorem; the vector is homogeneous and not normalised. -/
def cameraRay (K : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  K⁻¹ *ᵥ p

/-- The vertical slope `r_y / r_z` of a camera-frame ray direction `r`
with nonzero depth component. It is a definition, not a theorem. -/
def verticalSlope (r : Fin 3 → ℝ) : ℝ := r 1 / r 2

/-- The elevation angle `arctan (r_y / r_z)` of a camera-frame ray
direction `r` relative to the optical axis. It is a definition, not a
theorem; it assumes the principal values of `arctan`. -/
def elevation (r : Fin 3 → ℝ) : ℝ := Real.arctan (verticalSlope r)

/-- The frustum elevation shift of the principal row: `v₀ - c_y`, the
signed displacement of the image-centre row from the principal point. It is
a definition, not a theorem. -/
def elevationShift (v0 cy : ℝ) : ℝ := v0 - cy

/-- The third coordinate of the vanishing point of direction `d` under
intrinsics `kIntrinsics fx fy cx cy` and rotation `R` is the camera-frame
depth component `(R *ᵥ d) 2`. Proves this ideal algebraic row identity only;
it does not claim visibility or occlusion ordering. -/
theorem vanishingPoint_depth_kIntrinsics
    (fx fy cx cy : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ) :
    (vanishingPoint (kIntrinsics fx fy cx cy) R d) 2 = (R *ᵥ d) 2 := by
  unfold vanishingPoint
  exact kIntrinsics_depth_row fx fy cx cy (R *ᵥ d)

/-- The identity rotation is a level sensor: `IsLevelSensor 1`. Proves the
algebraic condition only. -/
theorem isLevelSensor_one :
    IsLevelSensor (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  simp [IsLevelSensor, verticalDir]

/-- Any yaw rotation about the vertical axis is a level sensor:
`IsLevelSensor (yawRotation φ)`. Proves the algebraic condition only; it is
not a physical calibration claim. -/
theorem isLevelSensor_yawRotation (φ : ℝ) :
    IsLevelSensor (yawRotation φ) := by
  simp [IsLevelSensor, yawRotation, verticalDir, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- On a level sensor (`IsLevelSensor R`), the world vertical vanishing point
is at infinity under any pinhole intrinsics `kIntrinsics fx fy cx cy`: its
third homogeneous coordinate is zero. Proves the ideal algebraic vanishing
point statement only; it does not model lens distortion, resampling,
visibility or physical calibration. -/
theorem level_sensor_vertical_vanishing_at_infinity
    (fx fy cx cy : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hlevel : IsLevelSensor R) :
    IsAtInfinity
      (vanishingPoint (kIntrinsics fx fy cx cy) R verticalDir) := by
  rw [IsAtInfinity, vanishingPoint_depth_kIntrinsics]
  exact hlevel

/-- The pitch rotation `pitchRotation θ` satisfies the rotation constraint:
`pitchRotation θᵀ * pitchRotation θ = 1` and `(pitchRotation θ).det = 1`.
Proves the algebraic rotation identities only; it is not a physical
calibration claim. -/
theorem pitchRotation_isRotation (θ : ℝ) :
    IsRotation (pitchRotation θ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pitchRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.cos_sq_add_sin_sq θ]
  · rw [Matrix.det_fin_three]
    simp [pitchRotation]
    nlinarith [Real.cos_sq_add_sin_sq θ]

/-- For a pitched camera `pitchRotation θ`, the third coordinate of the
world vertical vanishing point is `sin θ` for every choice of intrinsics
`kIntrinsics fx fy cx cy`; in particular it is independent of the principal
row `cy`. Proves the ideal algebraic vanishing-point coordinate only; it
does not model lens distortion, resampling or physical calibration. -/
theorem pitch_vertical_vanishing_depth
    (fx fy cx cy θ : ℝ) :
    (vanishingPoint (kIntrinsics fx fy cx cy) (pitchRotation θ)
        verticalDir) 2 = Real.sin θ := by
  rw [vanishingPoint_depth_kIntrinsics]
  simp [pitchRotation, verticalDir, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three]

/-- Shifting the principal row `cy` to any other value `cy'` leaves the
third coordinate of the pitched-camera vertical vanishing point unchanged:
both equal `sin θ`. Proves the ideal algebraic `cy`-independence only; it
does not prove any visibility or calibration statement. -/
theorem pitched_vertical_vanishing_depth_cy_independent
    (fx fy cx cy cy' θ : ℝ) :
    (vanishingPoint (kIntrinsics fx fy cx cy) (pitchRotation θ)
        verticalDir) 2 =
      (vanishingPoint (kIntrinsics fx fy cx cy') (pitchRotation θ)
        verticalDir) 2 := by
  rw [pitch_vertical_vanishing_depth, pitch_vertical_vanishing_depth]

/-- Negative shift-lens result: with a pitched world-to-camera rotation
`pitchRotation θ` and `sin θ ≠ 0`, shifting `c_y` in the intrinsic matrix
does not send the vertical vanishing point to infinity; its third coordinate
is `sin θ ≠ 0`. Proves the ideal algebraic negative result only; it does not
model lens distortion, resampling, visibility or physical calibration. -/
theorem pitched_vertical_vanishing_not_at_infinity
    (fx fy cx cy θ : ℝ) (hθ : Real.sin θ ≠ 0) :
    ¬ IsAtInfinity
      (vanishingPoint (kIntrinsics fx fy cx cy) (pitchRotation θ)
        verticalDir) := by
  rw [IsAtInfinity, pitch_vertical_vanishing_depth]
  exact hθ

/-- Back-projection formula for the general pinhole camera: for nonzero focal
lengths and homogeneous pixel `centerPixel u v = ![u, v, 1]`, the camera ray
is `![(u - cx) / fx, (v - cy) / fy, 1]`. Proves the ideal algebraic
back-projection formula only; it does not model lens distortion, resampling
or physical calibration. -/
theorem cameraRay_formula
    (fx fy cx cy u v : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    cameraRay (kIntrinsics fx fy cx cy) (centerPixel u v) =
      ![(u - cx) / fx, (v - cy) / fy, 1] := by
  unfold cameraRay centerPixel
  rw [inv_kIntrinsics fx fy cx cy hfx hfy]
  ext i
  fin_cases i <;>
    simp [kIntrinsicsInv, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
    field_simp [hfx, hfy] <;> ring

/-- The vertical slope of the optical-axis ray through the image centre is
`(v₀ - c_y) / fy` when the focal length `fy` is nonzero. Proves the ideal
algebraic slope identity only; it does not claim visibility or calibration. -/
theorem verticalSlope_cameraRay_center
    (fx fy cx cy u0 v0 : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    verticalSlope (cameraRay (kIntrinsics fx fy cx cy) (centerPixel u0 v0)) =
      (v0 - cy) / fy := by
  unfold verticalSlope
  rw [cameraRay_formula fx fy cx cy u0 v0 hfx hfy]
  simp

/-- The vertical slope of the image-centre ray equals the elevation shift
divided by `fy`: `(v₀ - c_y) / fy`. Proves the ideal algebraic identity
only; it does not model lens distortion or physical calibration. -/
theorem verticalSlope_cameraRay_center_eq_shift
    (fx fy cx cy u0 v0 : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    verticalSlope (cameraRay (kIntrinsics fx fy cx cy) (centerPixel u0 v0)) =
      elevationShift v0 cy / fy := by
  rw [verticalSlope_cameraRay_center fx fy cx cy u0 v0 hfx hfy]
  simp [elevationShift]

/-- Frustum elevation shift realizability: setting the principal row to
`c_y = v₀ - fy · tan θ_tilt` makes the elevation shift equal
`fy · tan θ_tilt` exactly, and makes the vertical slope of the image-centre
ray equal `tan θ_tilt`. Proves the ideal algebraic shift-slope identity
only; it does not model lens distortion, resampling, visibility or physical
calibration. -/
theorem shift_lens_elevation_shift
    (fx fy cx u0 v0 θ : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    elevationShift v0 (v0 - fy * Real.tan θ) = fy * Real.tan θ ∧
      verticalSlope
        (cameraRay (kIntrinsics fx fy cx (v0 - fy * Real.tan θ))
          (centerPixel u0 v0)) = Real.tan θ := by
  constructor
  · simp [elevationShift]
  · rw [verticalSlope_cameraRay_center_eq_shift fx fy cx
      (v0 - fy * Real.tan θ) u0 v0 hfx hfy]
    simp [elevationShift, hfy]

/-- With the shift-lens principal row `c_y = v₀ - fy · tan θ`, the elevation
of the image-centre ray is exactly `θ` for `θ ∈ (-π/2, π/2)`. Proves the
ideal algebraic elevation identity only; it does not model lens distortion,
resampling, visibility or physical calibration. -/
theorem central_ray_elevation_shift_lens
    (fx fy cx u0 v0 θ : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < Real.pi / 2) :
    elevation
      (cameraRay (kIntrinsics fx fy cx (v0 - fy * Real.tan θ))
        (centerPixel u0 v0)) = θ := by
  unfold elevation
  rw [(shift_lens_elevation_shift fx fy cx u0 v0 θ hfx hfy).2]
  exact Real.arctan_tan hθ₁ hθ₂

/-- Combined level-sensor shift-lens theorem: with a level sensor
(identity rotation), and principal row `c_y = v₀ - fy · tan θ_tilt`, (i) the
vertical vanishing point is at infinity, (ii) the elevation shift equals
`fy · tan θ_tilt`, and (iii) the image-centre ray has elevation `θ_tilt`
for `θ_tilt ∈ (-π/2, π/2)`. Proves the ideal algebraic geometry only; it
does not prove ray-cone equivalence, visibility or occlusion ordering,
physical calibration, or behaviour under resampling or lens distortion. -/
theorem level_sensor_shift_lens_geometry
    (fx fy cx u0 v0 θ : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0)
    (hθ₁ : -(Real.pi / 2) < θ) (hθ₂ : θ < Real.pi / 2) :
    IsAtInfinity
        (vanishingPoint (kIntrinsics fx fy cx (v0 - fy * Real.tan θ))
          (1 : Matrix (Fin 3) (Fin 3) ℝ) verticalDir) ∧
      elevationShift v0 (v0 - fy * Real.tan θ) = fy * Real.tan θ ∧
      elevation
        (cameraRay (kIntrinsics fx fy cx (v0 - fy * Real.tan θ))
          (centerPixel u0 v0)) = θ := by
  refine ⟨?_, ?_, ?_⟩
  · exact level_sensor_vertical_vanishing_at_infinity fx fy cx
      (v0 - fy * Real.tan θ) 1 isLevelSensor_one
  · exact (shift_lens_elevation_shift fx fy cx u0 v0 θ hfx hfy).1
  · exact central_ray_elevation_shift_lens fx fy cx u0 v0 θ hfx hfy hθ₁ hθ₂

/-- The rectification homography `H = K_shift * (R_pitch θ)ᵀ * K⁻¹` over
`ℝ`, parameterised by intrinsics `K`, shifted intrinsics `K_shift` and
pitch angle `θ`. It is a
definition, not a theorem; it is an algebraic map on homogeneous image
points, not a physical calibration claim. -/
def rectificationHomography (K Kshift : Matrix (Fin 3) (Fin 3) ℝ) (θ : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Kshift * (pitchRotation θ).transpose * K⁻¹

/-- Under the rectification homography `H = K_shift * (R_pitch θ)ᵀ * K⁻¹`,
a pitched-camera vertical vanishing point is mapped exactly to
`K_shift *ᵥ verticalDir`, hence to the line at infinity when a level-shift
intrinsic `K_shift` is used. Proves the ideal algebraic homography identity
only; it does not prove visibility or occlusion ordering, physical
calibration, or behaviour under resampling or lens distortion. -/
theorem rectification_maps_vertical_vanishing
    (fx fy cx cy cy' θ : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    rectificationHomography (kIntrinsics fx fy cx cy)
        (kIntrinsics fx fy cx cy') θ *ᵥ
      vanishingPoint (kIntrinsics fx fy cx cy) (pitchRotation θ)
        verticalDir =
      kIntrinsics fx fy cx cy' *ᵥ verticalDir := by
  have hunit : IsUnit (kIntrinsics fx fy cx cy).det := by
    rw [det_kIntrinsics]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hfx hfy)
  have hKinv : (kIntrinsics fx fy cx cy)⁻¹ * kIntrinsics fx fy cx cy = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hRtR : (pitchRotation θ).transpose * pitchRotation θ = 1 :=
    (pitchRotation_isRotation θ).1
  unfold rectificationHomography vanishingPoint
  calc
    (kIntrinsics fx fy cx cy' * (pitchRotation θ).transpose *
          (kIntrinsics fx fy cx cy)⁻¹) *ᵥ
        (kIntrinsics fx fy cx cy *ᵥ (pitchRotation θ *ᵥ verticalDir))
        = ((kIntrinsics fx fy cx cy' * (pitchRotation θ).transpose *
              (kIntrinsics fx fy cx cy)⁻¹) * kIntrinsics fx fy cx cy) *ᵥ
            (pitchRotation θ *ᵥ verticalDir) := by
          rw [Matrix.mulVec_mulVec]
    _ = (kIntrinsics fx fy cx cy' * (pitchRotation θ).transpose *
            ((kIntrinsics fx fy cx cy)⁻¹ * kIntrinsics fx fy cx cy)) *ᵥ
            (pitchRotation θ *ᵥ verticalDir) := by
          rw [Matrix.mul_assoc]
    _ = (kIntrinsics fx fy cx cy' * (pitchRotation θ).transpose) *ᵥ
            (pitchRotation θ *ᵥ verticalDir) := by
          rw [hKinv, Matrix.mul_one]
    _ = ((kIntrinsics fx fy cx cy' * (pitchRotation θ).transpose) *
            pitchRotation θ) *ᵥ verticalDir := by
          rw [Matrix.mulVec_mulVec]
    _ = (kIntrinsics fx fy cx cy' *
            ((pitchRotation θ).transpose * pitchRotation θ)) *ᵥ
            verticalDir := by
          rw [Matrix.mul_assoc]
    _ = kIntrinsics fx fy cx cy' *ᵥ verticalDir := by
          rw [hRtR, Matrix.mul_one]

/-- Corollary of the rectification homography: when `K_shift` is a pinhole
intrinsic matrix with shifted principal row `cy'`, the rectified vertical
vanishing point lies at infinity (its third homogeneous coordinate is zero).
Proves the ideal algebraic rectification statement only; it does not prove
ray-cone equivalence, visibility or occlusion ordering, physical calibration,
or behaviour under resampling or lens distortion. -/
theorem rectification_sends_vertical_vanishing_to_infinity
    (fx fy cx cy cy' θ : ℝ) (hfx : fx ≠ 0) (hfy : fy ≠ 0) :
    IsAtInfinity
      (rectificationHomography (kIntrinsics fx fy cx cy)
          (kIntrinsics fx fy cx cy') θ *ᵥ
        vanishingPoint (kIntrinsics fx fy cx cy) (pitchRotation θ)
          verticalDir) := by
  rw [IsAtInfinity, rectification_maps_vertical_vanishing fx fy cx cy cy' θ hfx hfy]
  unfold verticalDir
  simp [kIntrinsics, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end RiemannWorldFrustum
