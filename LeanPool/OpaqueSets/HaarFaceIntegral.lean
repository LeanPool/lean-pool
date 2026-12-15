/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarGauge
public import LeanPool.OpaqueSets.FaceNormalIntegral

/-! Haar-averaged slicing of an actual Borel subset of any affine hyperplane.
The normalizing factor depends only on the ambient dimension. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal BigOperators InnerProductSpace

theorem planeNormalLength_le_norm {m : ℕ} (ν : Space (m + 2)) :
    planeNormalLength ν ≤ ‖ν‖ := by
  have h := joinHeight_norm_sq (horizontalPart ν) (ν (Fin.last (m + 1)))
  rw [reconstruct_height] at h
  have g := joinHeight_norm_sq (horizontalPart (horizontalPart ν)) ((horizontalPart ν) (Fin.last m))
  rw [reconstruct_height] at g
  apply (Real.sqrt_le_iff).mpr
  exact ⟨norm_nonneg _, by nlinarith [sq_nonneg ‖horizontalPart (horizontalPart ν)‖]⟩

theorem continuous_sampled_normal {m : ℕ} (ν : Space (m + 2)) :
    Continuous (fun Q : FrameOrthogonal (m + 2) => planeNormalLength (haarFrameCoordinates Q ν))
      := by
  have hc (i : Fin (m + 2)) : Continuous (fun Q : FrameOrthogonal (m + 2) => haarFrameCoordinates
    Q ν
    i) := by
    simp only [haarFrameCoordinates_apply]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_subtype_val.matrix_elem j i).mul continuous_const
  exact Real.continuous_sqrt.comp (((hc (Fin.last m).castSucc).pow 2).add
    ((hc (Fin.last (m + 1))).pow 2))

private theorem exists_frame_normal {d : ℕ} (v w : Space d) (he : ‖v‖ = ‖w‖) :
    ∃ R : FrameOrthogonal d, haarFrameCoordinates R v = w := by
  let S := (ℝ ∙ (w - v))ᗮ.reflection
  have hS : S w = v := Submodule.reflection_sub he.symm
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let R : FrameOrthogonal d := ⟨S.toMatrix b.toBasis b.toBasis, S.toMatrix_mem_unitaryGroup b b⟩
  have ent (j i : Fin d) : R.val j i = S (b i) j := by
    change (LinearMap.toMatrix b.toBasis b.toBasis S.toLinearEquiv.toLinearMap) j i = _
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]; rfl
  refine ⟨R,?_⟩
  ext i
  calc
    _ = ⟪S (b i), v⟫_ℝ := by
      simp only [haarFrameCoordinates_apply, ent, PiLp.inner_apply, Real.inner_apply, mul_comm]
    _ = ⟪b i, w⟫_ℝ := by rw [← hS, S.inner_map_map]
    _ = w i := EuclideanSpace.basisFun_inner (Fin d) ℝ w i

/-- The standard basis vector along the last coordinate. -/
noncomputable def lastNormal (m : ℕ) : Space (m + 2) :=
  EuclideanSpace.basisFun (Fin (m + 2)) ℝ (Fin.last (m + 1))

/-- The common mean projected length of a unit normal. -/
noncomputable def meanNormalLength (m : ℕ) : ℝ :=
  ∫ Q, planeNormalLength (haarFrameCoordinates Q (lastNormal m)) ∂orthogonalHaar (m + 2)

theorem meanNormalLength_eq {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1) :
    (∫ Q, planeNormalLength (haarFrameCoordinates Q ν) ∂orthogonalHaar (m + 2)) =
      meanNormalLength m := by
  obtain ⟨R, hR⟩ := exists_frame_normal ν (lastNormal m)
    (by simp only [hν, lastNormal, OrthonormalBasis.norm_eq_one])
  rw [← integral_mul_left_eq_self (fun Q => planeNormalLength (haarFrameCoordinates Q ν)) R]
  simp only [haarFrameCoordinates_mul, hR, meanNormalLength]

theorem meanNormalLength_bounds (m : ℕ) : 0 < meanNormalLength m ∧ meanNormalLength m ≤ 1 := by
  let f := fun Q : FrameOrthogonal (m + 2) => planeNormalLength (haarFrameCoordinates Q
    (lastNormal m))
  have hc : Continuous f := continuous_sampled_normal _
  have hi := hc.integrable_of_hasCompactSupport (μ := orthogonalHaar (m + 2))
    (HasCompactSupport.of_compactSpace _)
  have hone : haarFrameCoordinates (1 : FrameOrthogonal (m + 2)) (lastNormal m) = lastNormal m := by
    ext i
    simp [haarFrameCoordinates_apply, Matrix.one_apply]
  have h1 : f 1 ≠ 0 := by
    change planeNormalLength (haarFrameCoordinates (1 : FrameOrthogonal (m + 2)) (lastNormal m)) ≠ 0
    rw [hone, planeNormalLength]
    have hl : lastNormal m (Fin.last (m + 1)) = 1 := by
      simp [lastNormal, EuclideanSpace.basisFun_apply]
    rw [hl]
    exact (Real.sqrt_pos.2 (by positivity)).ne'
  exact ⟨integral_pos_of_integrable_nonneg_ne_zero hc hi (fun Q => Real.sqrt_nonneg _) h1, by
    calc
      meanNormalLength m = ∫ Q, f Q ∂orthogonalHaar (m + 2) := rfl
      _ ≤ ∫ _ : FrameOrthogonal (m + 2), (1 : ℝ) ∂orthogonalHaar (m + 2) := by
        apply integral_mono hi (integrable_const _)
        intro Q
        exact (planeNormalLength_le_norm _).trans_eq (by simp [lastNormal])
      _ = 1 := by simp⟩

/-- The perpendicular offset of a point with respect to the sampled two-plane. -/
noncomputable def rotatedOffset {m : ℕ} (Q : FrameOrthogonal (m + 2)) (x : Space
  (m + 2)) : Space m :=
  faceOffset m (haarFrameCoordinates Q x)

theorem rotated_face_section_data {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1)
    (d : ℝ) (F : Set (Space (m + 2))) (hm : MeasurableSet F)
    (hF : ∀ z ∈ F, ⟪ν, z⟫_ℝ = d) (Q : FrameOrthogonal (m + 2)) :
    AEMeasurable (fun y : Space m => hmeasure 1 (F ∩ (rotatedOffset Q ⁻¹' {y}))) volume ∧
    (∫⁻ y : Space m, hmeasure 1 (F ∩ (rotatedOffset Q ⁻¹' {y}))) =
      ENNReal.ofReal (planeNormalLength (haarFrameCoordinates Q ν)) * hmeasure (m + 1) F := by
  let S := haarFrameCoordinates Q
  have h := hyperplane_section_data (S ν) (by simpa using hν) d (S '' F)
    (S.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hm)
    (by rintro _ ⟨x, hx, rfl⟩; rw [S.inner_map_map, hF x hx])
  have he (y : Space m) : (S '' F) ∩ (faceOffset m ⁻¹' {y}) = S '' (F ∩ (rotatedOffset Q ⁻¹' {y}))
    := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hx, hy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hy⟩
  simpa only [he, hmeasure, S.isometry.euclideanHausdorffMeasure_image] using h

theorem rotated_face_section_integral {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1)
    (d : ℝ) (F : Set (Space (m + 2))) (hm : MeasurableSet F)
    (hF : ∀ z ∈ F, ⟪ν, z⟫_ℝ = d) (Q : FrameOrthogonal (m + 2)) :
    (∫⁻ y : Space m, hmeasure 1 (F ∩ (rotatedOffset Q ⁻¹' {y}))) =
      ENNReal.ofReal (planeNormalLength (haarFrameCoordinates Q ν)) * hmeasure (m + 1) F :=
  (rotated_face_section_data ν hν d F hm hF Q).2

/-- Averaging over all orientations removes any dependence on face orientation.
The formula includes unbounded measurable faces and tangent directions. -/
theorem averaged_flat_face_coarea {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1)
    (d : ℝ) (F : Set (Space (m + 2))) (hm : MeasurableSet F)
    (hF : ∀ z ∈ F, ⟪ν, z⟫_ℝ = d) :
    (∫⁻ Q, (∫⁻ y : Space m, hmeasure 1 (F ∩ (rotatedOffset Q ⁻¹' {y}))) ∂orthogonalHaar (m + 2)) =
      ENNReal.ofReal (meanNormalLength m) * hmeasure (m + 1) F := by
  simp only [rotated_face_section_integral ν hν d F hm hF]
  have hc := continuous_sampled_normal ν
  have hi := hc.integrable_of_hasCompactSupport (μ := orthogonalHaar (m + 2))
    (HasCompactSupport.of_compactSpace _)
  have hmeas : Measurable (fun Q : FrameOrthogonal (m + 2) =>
      ENNReal.ofReal (planeNormalLength (haarFrameCoordinates Q ν))) :=
    (ENNReal.continuous_ofReal.comp hc).measurable
  rw [lintegral_mul_const _ hmeas,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => Real.sqrt_nonneg _),
    meanNormalLength_eq ν hν]

end OpaqueSets
