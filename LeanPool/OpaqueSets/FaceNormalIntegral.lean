/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.FaceCoarea

/-! Exact fixed-direction coarea for every Borel subset of an affine hyperplane. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

private theorem split_height_inner {k : ℕ} (x y : Space (k + 1)) :
    ⟪x, y⟫_ℝ = ⟪horizontalPart x, horizontalPart y⟫_ℝ + x (Fin.last k) * y (Fin.last k) := by
  have h := joinHeight_inner (horizontalPart x) (horizontalPart y) (x (Fin.last k)) (y (Fin.last k))
  rwa [reconstruct_height, reconstruct_height] at h

/-- Length of the projection of the ambient normal to the section plane. -/
noncomputable def planeNormalLength {m : ℕ} (ν : Space (m + 2)) : ℝ :=
  Real.sqrt (((horizontalPart ν) (Fin.last m)) ^ 2 + (ν (Fin.last (m + 1))) ^ 2)

private theorem root_div_scale {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Real.sqrt (1 + (a / c) ^ 2) = Real.sqrt (a ^ 2 + c ^ 2) / c := by
  apply (eq_div_iff hc.ne').mpr
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hc.ne']; ring

private theorem face_with_last_normal {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1)
    (d : ℝ) (F : Set (Space (m + 2))) (hm : MeasurableSet F)
    (hF : ∀ z ∈ F, ⟪ν, z⟫_ℝ = d) (hc : ν (Fin.last (m + 1)) ≠ 0) :
    AEMeasurable (fun y : Space m => hmeasure 1 (F ∩ (faceOffset m ⁻¹' {y}))) volume ∧
    (∫⁻ y : Space m, hmeasure 1 (F ∩ (faceOffset m ⁻¹' {y}))) =
      ENNReal.ofReal (planeNormalLength ν) * hmeasure (m + 1) F := by
  let c := ν (Fin.last (m + 1))
  let w := horizontalPart ν
  let b := w (Fin.last m)
  let v := (-c⁻¹) • w
  have hg (z) (hz : z ∈ F) : z (Fin.last (m + 1)) = d / c + ⟪v, horizontalPart z⟫_ℝ := by
    have h := hF z hz
    rw [split_height_inner] at h
    change ⟪w, horizontalPart z⟫_ℝ + c * z _ = d at h
    dsimp only [v]
    rw [real_inner_smul_left]
    field_simp [show c ≠ 0 from hc]
    linarith
  obtain ⟨hmeas, he⟩ := affine_graph_section_data v (d / c) F hm hg
  refine ⟨hmeas,?_⟩
  rw [he]
  have h1 : ‖w‖ ^ 2 + c ^ 2 = 1 := by
    have h := joinHeight_norm_sq w c
    change ‖joinHeight (horizontalPart ν) (ν (Fin.last (m + 1)))‖ ^ 2 = _ at h
    rw [reconstruct_height, hν, one_pow] at h
    exact h.symm
  have ha : 0 < |c| := abs_pos.mpr hc
  have hn : ‖v‖ = ‖w‖ / |c| := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, div_eq_inv_mul]
  have hb : (v (Fin.last m)) ^ 2 = (b / |c|) ^ 2 := by
    change ((-c⁻¹) * b) ^ 2 = (b / |c|) ^ 2
    simp [mul_pow, sq_abs, div_eq_inv_mul]
  have hratio : Real.sqrt (1 + (v (Fin.last m)) ^ 2) / Real.sqrt (1 + ‖v‖ ^ 2) = planeNormalLength ν
    := by
    rw [hn, hb, root_div_scale ha, root_div_scale ha, sq_abs, h1, Real.sqrt_one]
    change Real.sqrt (b ^ 2 + c ^ 2) / |c| / (1 / |c|) = Real.sqrt (b ^ 2 + c ^ 2)
    field_simp [ha.ne']
  rw [hratio]

private noncomputable def switchPlaneAxes (m : ℕ) : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)))

private theorem switch_apply {m : ℕ} (z : Space (m + 2)) (i : Fin (m + 2)) :
    switchPlaneAxes m z i = z (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) i) := rfl

private theorem offset_switch {m : ℕ} (z : Space (m + 2)) :
    faceOffset m (switchPlaneAxes m z) = faceOffset m z := by
  ext i
  change switchPlaneAxes m z i.castSucc.castSucc = _
  rw [switch_apply, Equiv.swap_apply_of_ne_of_ne]
  · rfl
  · intro h
    have hh := congrArg Fin.val h
    change i.val = m at hh
    omega
  · exact Fin.castSucc_ne_last _

/-- The integrand uses the actual intersection with each plane, including
the singular directions in which almost every plane misses the face. -/
theorem hyperplane_section_data {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1)
    (d : ℝ) (F : Set (Space (m + 2))) (hm : MeasurableSet F)
    (hF : ∀ z ∈ F, ⟪ν, z⟫_ℝ = d) :
    AEMeasurable (fun y : Space m => hmeasure 1 (F ∩ (faceOffset m ⁻¹' {y}))) volume ∧
    (∫⁻ y : Space m, hmeasure 1 (F ∩ (faceOffset m ⁻¹' {y}))) =
      ENNReal.ofReal (planeNormalLength ν) * hmeasure (m + 1) F := by
  classical
  by_cases hc : ν (Fin.last (m + 1)) = 0
  swap
  · exact face_with_last_normal ν hν d F hm hF hc
  by_cases hb : ν (Fin.last m).castSucc = 0
  · let u := horizontalPart (horizontalPart ν)
    have heq (z : Space (m + 2)) : ⟪ν, z⟫_ℝ = ⟪u, faceOffset m z⟫_ℝ := by
      rw [split_height_inner ν z, split_height_inner (horizontalPart ν) (horizontalPart z)]
      simp only [horizontalPart_apply, hb, hc, zero_mul, add_zero]; rfl
    have hnon : ⟪u, faceOffset m ν⟫_ℝ = 1 := by
      rw [← heq, real_inner_self_eq_norm_sq, hν, one_pow]
    let L := (innerSL ℝ u).toLinearMap
    let H := (affineSpan ℝ ({d} : Set ℝ)).comap L.toAffineMap
    have hmem (y : Space m) : y ∈ H ↔ ⟪u, y⟫_ℝ = d := by
      change L y ∈ affineSpan ℝ ({d} : Set ℝ) ↔ _
      rw [AffineSubspace.mem_affineSpan_singleton]; rfl
    have hproper : H ≠ ⊤ := by
      intro h
      have hall (y : Space m) : y ∈ H := by rw [h]; trivial
      have hzero := (hmem 0).mp (hall 0)
      have hone := (hmem _).mp (hall (faceOffset m ν))
      simp only [inner_zero_right] at hzero
      linarith
    have h0 := Measure.addHaar_affineSubspace (volume : Measure (Space m)) H hproper
    have hf : (fun y : Space m => hmeasure 1 (F ∩ (faceOffset m ⁻¹' {y}))) =ᵐ[volume] 0 := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with y hy
      have hE : F ∩ (faceOffset m ⁻¹' {y}) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        rintro z ⟨hz, hyz⟩
        apply hy
        apply (hmem y).mpr
        rw [← (show faceOffset m z = y from hyz), ← heq, hF z hz]
      simp [hE]
    refine ⟨aemeasurable_const.congr hf.symm,?_⟩
    rw [lintegral_congr_ae hf]
    simp [planeNormalLength, hb, hc]
  · let S := switchPlaneAxes m
    have hlast (z : Space (m + 2)) : S z (Fin.last (m + 1)) = z (Fin.last m).castSucc := by
      rw [show S z _ = _ from switch_apply z _, Equiv.swap_apply_right]
    have hnext (z : Space (m + 2)) : S z (Fin.last m).castSucc = z (Fin.last (m + 1)) := by
      rw [show S z _ = _ from switch_apply z _, Equiv.swap_apply_left]
    have h := face_with_last_normal (S ν) (by simpa using hν) d (S '' F)
      ((S.toHomeomorph.measurableEmbedding.measurableSet_image).mpr hm)
      (by rintro _ ⟨z, hz, rfl⟩; simpa only [S.inner_map_map] using hF z hz)
      (by rwa [hlast])
    have hset (y : Space m) : (S '' F) ∩ (faceOffset m ⁻¹' {y}) =
        S '' (F ∩ (faceOffset m ⁻¹' {y})) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        refine ⟨x, ⟨hx, ?_⟩, rfl⟩
        have hOff : faceOffset m (S x) = faceOffset m x := offset_switch (m := m) x
        exact hOff.symm.trans (show faceOffset m (S x) = y from hy)
      · rintro ⟨x, ⟨hx, hy⟩, rfl⟩
        refine ⟨⟨x, hx, rfl⟩, ?_⟩
        have hOff : faceOffset m (S x) = faceOffset m x := offset_switch (m := m) x
        exact hOff.trans (show faceOffset m x = y from hy)
    have hlen : planeNormalLength (S ν) = planeNormalLength ν := by
      simp only [planeNormalLength, horizontalPart_apply, hlast, hnext, add_comm]
    simpa only [hset, hmeasure, S.isometry.euclideanHausdorffMeasure_image, hlen] using h

theorem hyperplane_section_integral {m : ℕ} (ν : Space (m + 2)) (hν : ‖ν‖ = 1)
    (d : ℝ) (F : Set (Space (m + 2))) (hm : MeasurableSet F)
    (hF : ∀ z ∈ F, ⟪ν, z⟫_ℝ = d) :
    (∫⁻ y : Space m, hmeasure 1 (F ∩ (faceOffset m ⁻¹' {y}))) =
      ENNReal.ofReal (planeNormalLength ν) * hmeasure (m + 1) F :=
  (hyperplane_section_data ν hν d F hm hF).2

end OpaqueSets
