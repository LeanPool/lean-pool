/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Range

/-! Exceptional offsets of a rank-deficient flat face. The result concerns
the fiber sets themselves and simultaneously handles countably many faces. -/

@[expose] public section

namespace OpaqueSets

open MeasureTheory Set Filter
open scoped ENNReal

/-- If the projection restricted to a face's affine hull fails to be onto,
then almost every offset misses the entire face. -/
theorem singular_face_sections_empty {p n m : ℕ}
    (A : Space p →ᵃ[ℝ] Space n) (π : Space n →ᵃ[ℝ] Space m)
    (hsing : ¬ Function.Surjective (π.comp A)) {F : Set (Space n)}
    (hF : F ⊆ Set.range A) :
    ∀ᵐ y ∂(volume : Measure (Space m)), F ∩ π ⁻¹' {y} = ∅ := by
  have hnull : (volume : Measure (Space m)) (Set.range (π.comp A)) = 0 :=
    Measure.addHaar_affineSubspace volume (π.comp A).range
      (fun h => hsing ((π.comp A).range_eq_top_iff_surjective.mp h))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz, hzy⟩
  obtain ⟨x, rfl⟩ := hF hz
  exact hy ⟨x, hzy⟩

/-- Countably many rank-deficient faces together give zero sliced length.
No finite measure or measurability of the faces is required. -/
theorem countable_singular_faces_coarea {p n m : ℕ}
    (A : ℕ → Space p →ᵃ[ℝ] Space n) (π : Space n →ᵃ[ℝ] Space m)
    (hsing : ∀ i, ¬ Function.Surjective (π.comp (A i))) (F : ℕ → Set (Space n))
    (hF : ∀ i, F i ⊆ Set.range (A i)) :
    (∫⁻ y : Space m, hmeasure 1 ((⋃ i, F i) ∩ π ⁻¹' {y})) = 0 := by
  have ha : ∀ᵐ y ∂(volume : Measure (Space m)), ∀ i, F i ∩ π ⁻¹' {y} = ∅ :=
    ae_all_iff.mpr (fun i => singular_face_sections_empty (A i) π (hsing i) (hF i))
  have hz : (fun y : Space m => hmeasure 1 ((⋃ i, F i) ∩ π ⁻¹' {y}))
      =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [ha] with y hy
    simp only [Set.iUnion_inter, hy, iUnion_empty, measure_empty]
  rw [lintegral_congr_ae hz, lintegral_zero]

end OpaqueSets
