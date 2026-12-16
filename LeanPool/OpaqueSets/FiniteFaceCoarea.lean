/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.HaarFaceIntegral
public import LeanPool.OpaqueSets.HaarWidth
public import LeanPool.OpaqueSets.PolytopeBoundary
public import LeanPool.OpaqueSets.FiniteInfimum
public import Mathlib.Analysis.Convex.StrictConvexBetween
public import Mathlib.Analysis.InnerProductSpace.Convex

/-! Averaged coarea for finite unions, in the centered charts used for John axes. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory
open scoped ENNReal BigOperators InnerProductSpace

/-- The orientation integral and offset integral both use the actual planar preimage. -/
structure SurfaceSliceMass {m : ℕ} (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2))
    (S : Set (Space (m + 2))) : Prop where
  /-- For each orientation, the sectional measure is measurable up to null sets. -/
  offsets : ∀ Q, AEMeasurable (fun y => hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S)) volume
  /-- The offset-integrated sectional measure is measurable in the orientation. -/
  orientations : Measurable (fun Q => ∫⁻ y, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S))
  /-- The average slice mass is a fixed factor times the ambient surface measure. -/
  average : (∫⁻ Q, (∫⁻ y, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S)) ∂orthogonalHaar (m + 2)) =
    ENNReal.ofReal (meanNormalLength m) * hmeasure (m + 1) S

private theorem one_face_centered {m : ℕ} (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (S : Set (Space (m + 2)))
    (ν : Space (m + 2)) (hν : ‖ν‖ = 1) (b : ℝ) (hm : MeasurableSet S)
    (hS : ∀ x ∈ S, ⟪ν, x⟫_ℝ = b) :
    SurfaceSliceMass c U S := by
  let E := (AffineIsometryEquiv.vaddConst ℝ (-c)).trans U.toAffineIsometryEquiv
  have hE x : E x = U (x - c) := by simp [E, sub_eq_add_neg]
  have hnorm : ‖U ν‖ = 1 := by simpa using hν
  have hm' := E.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hm
  have hs' : ∀ z ∈ E '' S, ⟪U ν, z⟫_ℝ = b - ⟪ν, c⟫_ℝ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hE, U.inner_map_map, inner_sub_right, hS x hx]
  have he (Q : FrameOrthogonal (m + 2)) (y : Space m) :
      hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S) =
        hmeasure 1 ((E '' S) ∩ (rotatedOffset Q ⁻¹' {y})) := by
    let e := haarPlaneChart c U Q y
    have hset : (E ∘ e) '' (e ⁻¹' S) = (E '' S) ∩ (rotatedOffset Q ⁻¹' {y}) := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨⟨e z, hz, rfl⟩,?_⟩
        change faceOffset m (haarFrameCoordinates Q (E (haarPlaneChart c U Q y z))) = y
        rw [hE, haarPlaneChart_apply, add_sub_cancel_right, U.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        exact offsetBlock_join y z
      · rintro ⟨⟨w, hw, rfl⟩, hy⟩
        let v := haarFrameCoordinates Q (E w)
        have hv : offsetBlock v = y := hy
        have hx : e (planeBlock v) = w := by
          change haarPlaneChart c U Q y (planeBlock v) = w
          rw [haarPlaneChart_apply, ← hv, frameJoin_blocks]
          simp [v, hE]
        exact ⟨planeBlock v, show e (planeBlock v) ∈ S by rwa [hx], congrArg E hx⟩
    rw [← hset]
    exact ((E.isometry.comp e.isometry).euclideanHausdorffMeasure_image (d := 1) _).symm
  have hd Q := rotated_face_section_data (U ν) hnorm _ (E '' S) hm' hs' Q
  refine ⟨fun Q => by simpa only [he] using (hd Q).1,?_,?_⟩
  · have hslice (Q : FrameOrthogonal (m + 2)) :
        (∫⁻ y : Space m, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' S)) =
          ENNReal.ofReal (planeNormalLength (haarFrameCoordinates Q (U ν))) *
            hmeasure (m + 1) (E '' S) := by
        simp only [he]
        exact (hd Q).2
    simp only [hslice]
    exact (ENNReal.continuous_ofReal.comp (continuous_sampled_normal (U ν))).measurable.mul
      measurable_const
  · have hmeasureE : hmeasure (m + 1) (E '' S) = hmeasure (m + 1) S :=
      E.isometry.euclideanHausdorffMeasure_image S
    simp only [he, ← hmeasureE]
    exact averaged_flat_face_coarea (U ν) hnorm _ (E '' S) hm' hs'

theorem finite_disjoint_surface_mass {m : ℕ} {ι : Type*} [Finite ι]
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) (F : ι → Set (Space (m + 2)))
    (hm : ∀ i, MeasurableSet (F i)) (hd : Pairwise fun i j => Disjoint (F i) (F j))
    (hn : ∀ i, ∃ (ν : Space (m + 2)) (b : ℝ), ‖ν‖ = 1 ∧ ∀ x ∈ F i, ⟪ν, x⟫_ℝ = b) :
    SurfaceSliceMass c U (⋃ i, F i) := by
  classical
  let := Fintype.ofFinite ι
  choose ν b hν hF using hn
  let D i := one_face_centered c U (F i) (ν i) (hν i) (b i) (hm i) (hF i)
  let f i Q y := hmeasure 1 (haarPlaneChart c U Q y ⁻¹' F i)
  have he Q y : hmeasure 1 (haarPlaneChart c U Q y ⁻¹' (⋃ i, F i)) = ∑ i, f i Q y := by
    rw [preimage_iUnion, measure_iUnion, tsum_fintype]
    · intro i j hij
      exact (hd hij).preimage _
    · exact fun i => (hm i).preimage (haarPlaneChart c U Q y).continuous.measurable
  have hi Q : (∫⁻ y, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' (⋃ i, F i))) =
      ∑ i, ∫⁻ y, f i Q y := by
    simp only [he]
    exact lintegral_finsetSum' Finset.univ (f := fun i => f i Q)
      (fun i _ => (D i).offsets Q)
  refine ⟨fun Q => ?_,?_,?_⟩
  · simp only [he]
    exact Finset.aemeasurable_fun_sum _ fun i _ => (D i).offsets Q
  · simp only [hi]
    exact Finset.measurable_fun_sum _ fun i _ => (D i).orientations
  · simp only [hi]
    rw [lintegral_finsetSum Finset.univ (f := fun i Q => ∫⁻ y, f i Q y)
      (fun i _ => (D i).orientations)]
    change (∑ i, ∫⁻ Q, (∫⁻ y, hmeasure 1 (haarPlaneChart c U Q y ⁻¹' F i)) ∂orthogonalHaar
      (m + 2)) = _
    simp_rw [(D _).average]
    rw [measure_iUnion hd hm, tsum_fintype, Finset.mul_sum]

theorem polytope_surface_slice_mass {m : ℕ} (V : Finset (Space (m + 2)))
    (hP : FullBody (convexHull ℝ (V : Set (Space (m + 2))))) (c : Space (m + 2))
    (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) :
    SurfaceSliceMass c U (frontier (convexHull ℝ (V : Set (Space (m + 2))))) := by
  obtain ⟨n, F, u, b, hm, hd, he, hu, hF, _⟩ := polytope_boundary_patches V hP
  rw [← he]
  exact finite_disjoint_surface_mass c U F hm hd (fun i => ⟨u i, b i, hu i, hF i⟩)

theorem rectangle_measure_ne_top {k : ℕ} (f : Space k → Space (k + 1))
    (hf : Isometry f) (w : Fin k → ℝ) : hmeasure k (f '' coordinateRectangle w) ≠ ∞ := by
  rw [hf.euclideanHausdorffMeasure_image, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact (coordinateRectangle_compact w).measure_lt_top.ne

private theorem rectangle_unit_normal {k : ℕ} (f : Space k → Space (k + 1))
    (hf : Isometry f) : ∃ (ν : Space (k + 1)) (b : ℝ), ‖ν‖ = 1 ∧ ∀ x, ⟪ν, f x⟫_ℝ = b := by
  let g := hf.affineIsometryOfStrictConvexSpace
  let V := LinearMap.range g.linearIsometry.toLinearMap
  have hv : Module.finrank ℝ V = k := by
    rw [LinearMap.finrank_range_of_inj g.linearIsometry.injective, finrank_euclideanSpace_fin]
  have hd := V.finrank_add_finrank_orthogonal
  rw [hv, finrank_euclideanSpace_fin] at hd
  let j : Fin (Module.finrank ℝ Vᗮ) := ⟨0, by omega⟩
  let ν := stdOrthonormalBasis ℝ Vᗮ j
  refine ⟨ν,⟪(ν : Space (k + 1)), f 0⟫_ℝ, (stdOrthonormalBasis ℝ Vᗮ).norm_eq_one j,?_⟩
  intro x
  have hvx : f x - f 0 ∈ V := by
    refine ⟨x - 0,?_⟩
    exact g.toAffineMap.linear_apply_vsub x 0
  have hx := Submodule.inner_left_of_mem_orthogonal hvx ν.property
  rw [inner_sub_right, sub_eq_zero] at hx
  exact hx

theorem rectangle_union_slice_mass {m : ℕ} {ι : Type*} [Finite ι]
    (F : ι → Set (Space (m + 2))) (hf : ∀ i, ∃ (f : Space (m + 1) → Space (m + 2))
      (w : Fin (m + 1) → ℝ), Isometry f ∧ F i = f '' coordinateRectangle w)
    (c : Space (m + 2)) (U : Space (m + 2) ≃ₗᵢ[ℝ] Space (m + 2)) :
    SurfaceSliceMass c U (⋃ i, F i) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  let R (i : Fin (Fintype.card ι)) := F (e.symm i)
  choose f w hiso he using hf
  have hm (i) : MeasurableSet (R i) := by
    change MeasurableSet (F (e.symm i))
    rw [he]
    exact ((coordinateRectangle_compact _).image (hiso _).continuous).isClosed.measurableSet
  have heq : (⋃ i, disjointed R i) = ⋃ j, F j := by
    rw [iUnion_disjointed]
    exact e.symm.surjective.iUnion_comp F
  rw [← heq]
  have hmd (i : Fin (Fintype.card ι)) : MeasurableSet (disjointed R i) := by
    rw [disjointed_apply, Finset.sup_set_eq_biUnion]
    exact (hm i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j)
  apply finite_disjoint_surface_mass c U _ hmd (disjoint_disjointed R)
  intro i
  let j := e.symm i
  obtain ⟨ν, b, hν, hn⟩ := rectangle_unit_normal (f j) (hiso j)
  refine ⟨ν, b, hν,?_⟩
  intro x hx
  have hj : x ∈ F j := disjointed_subset R i hx
  rw [he] at hj
  obtain ⟨z, _, rfl⟩ := hj
  exact hn z

end OpaqueSets
