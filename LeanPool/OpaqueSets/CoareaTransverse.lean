/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.CoareaFlat

/-! A full-rank affine offset projection on a face automatically admits the
transverse coordinates used in the flat coarea formula. -/

@[expose] public section

namespace OpaqueSets

open Set MeasureTheory Function Module
open scoped ENNReal

/-- A surjective affine map from dimension m+1 to m is coordinate projection
after a change of affine coordinates in its source. -/
theorem transverse_coordinates {m : ℕ} (q : Space (m + 1) →ᵃ[ℝ] Space m)
    (hs : Surjective q) : ∃ e : SheetParameter m ≃ᵃ[ℝ] Space (m + 1),
      ∀ (y : Space m) (t : ℝ), q (e (WithLp.toLp 2 (y, t))) = y := by
  let L := q.linear
  have hsur : Surjective L := q.linear_surjective_iff.mpr hs
  have hrange : L.range = ⊤ := LinearMap.range_eq_top.mpr hsur
  obtain ⟨g, hg⟩ := L.exists_rightInverse_of_surjective hrange
  have hright : Function.RightInverse g L := LinearMap.ext_iff.mp hg
  have hdim : finrank ℝ L.range + finrank ℝ L.ker = finrank ℝ (Space (m + 1)) :=
    L.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hdim
  let b : ℝ ≃ₗ[ℝ] L.ker := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; omega)
  let G : Space m × ℝ →ₗ[ℝ] Space (m + 1) := g.coprod (L.ker.subtype.comp b.toLinearMap)
  have hG : Surjective G := by
    intro z
    let v : L.ker := ⟨z - g (L z), by
      change L (z - g (L z)) = 0
      rw [map_sub, hright, sub_self]⟩
    refine ⟨(L z, b.symm v), ?_⟩
    change g (L z) + (b (b.symm v)).val = z
    rw [b.apply_symm_apply]
    change g (L z) + (z - g (L z)) = z
    abel
  have hEq : Module.finrank ℝ (Space m × ℝ) = Module.finrank ℝ (Space (m + 1)) := by
    simp [Module.finrank_prod, Space]
  let E := (WithLp.linearEquiv 2 ℝ (Space m × ℝ)).trans
    (LinearEquiv.ofBijective G ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      hEq).mpr hG, hG⟩)
  obtain ⟨z₀, hz₀⟩ := hs 0
  refine ⟨E.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ z₀), ?_⟩
  intro y t
  change q (G (y, t) +ᵥ z₀) = y
  rw [q.map_vadd, hz₀]
  change L (g y + (b t).val) + 0 = y
  rw [map_add, hright, show L (b t).val = 0 from (b t).property, add_zero, add_zero]

/-- Exact coarea of any Borel face in a transverse affine hull, starting
from a parametrization of the hull and without assuming adapted coordinates. -/
theorem transverse_face_coarea {m n : ℕ} (A : Space (m + 1) →ᵃ[ℝ] Space n)
    (π : Space n →ᵃ[ℝ] Space m) (hs : Surjective (π.comp A))
    {F : Set (Space n)} (hm : MeasurableSet F) (hsub : F ⊆ Set.range A) :
    ∃ B : SheetParameter m →ᵃ[ℝ] Space n,
      (∀ (y : Space m) (t : ℝ), π (B (WithLp.toLp 2 (y, t))) = y) ∧
      Set.range B = Set.range A ∧
      ENNReal.ofReal B.linear.normDet * (∫⁻ y : Space m, hmeasure 1 (F ∩ π ⁻¹' {y})) =
        ENNReal.ofReal (B.comp (sheetFiber (0 : Space m))).linear.normDet * hmeasure (m + 1) F := by
  obtain ⟨e, he⟩ := transverse_coordinates (π.comp A) hs
  let B := A.comp e.toAffineMap
  have hr : Set.range B = Set.range A := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨e.symm x, congrArg A (e.apply_symm_apply x)⟩
  let D := (fun yt : Space m × ℝ => B (WithLp.toLp 2 yt)) ⁻¹' F
  have hD : MeasurableSet D := hm.preimage
    (B.continuous_of_finiteDimensional.measurable.comp (WithLp.volume_preserving_toLp
      (Space m) ℝ).measurable)
  have hpatch : sheetPatch B D = F := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hrz : z ∈ Set.range B := hr.symm ▸ hsub hz
      obtain ⟨w, rfl⟩ := hrz
      exact ⟨w, hz, rfl⟩
  exact ⟨B, he, hr, by simpa only [hpatch] using affineSheet_coarea B π he D hD.nullMeasurableSet⟩

end OpaqueSets
