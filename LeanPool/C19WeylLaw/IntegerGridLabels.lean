/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.ThreeDimensionalBall

/-!
# Integer labels and the scaled unit grid

The C19 continuum box count indexes actual integer triples. Mathlib's
lattice-point theorem counts their embedded points in a scaled real grid.
The map below preserves one label per point at every positive scale.
-/

@[expose] public section

namespace WeylC19

open Pointwise
noncomputable section


/-- Put an integer triple in the real coordinate grid at scale `N`. -/
def integerGridPoint (N : ℕ) (label : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun axis => (label axis : ℝ) / (N : ℝ)

/-- Two integer labels cannot produce the same scaled point when `N > 0`. -/
theorem integer_grid_point_injective (N : ℕ) (hN : N ≠ 0) :
    Function.Injective (integerGridPoint N) := by
  intro first second heq
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  funext axis
  have hcoord := congrFun heq axis
  have hcast : ((first axis : ℤ) : ℝ) = ((second axis : ℤ) : ℝ) := by
    exact (div_left_inj₀ hNR).mp hcoord
  exact_mod_cast hcast

/-- Every integer triple has a point in Mathlib's scaled canonical grid. -/
theorem integer_grid_point_mem (N : ℕ) [NeZero N] (label : Fin 3 → ℤ) :
    integerGridPoint N label ∈
      (N : ℝ)⁻¹ • (↑(Submodule.span ℤ
        (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) := by
  apply BoxIntegral.unitPartition.mem_smul_span_iff.mpr
  intro axis
  refine ⟨label axis, ?_⟩
  change (label axis : ℝ) =
    (N : ℝ) * ((label axis : ℝ) / (N : ℝ))
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  field_simp [hNR]

/-- The scaled canonical grid contains exactly the embedded integer triples. -/
theorem scaled_integer_grid_eq_range (N : ℕ) [NeZero N] :
    (N : ℝ)⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) =
      Set.range (integerGridPoint N) := by
  ext point
  constructor
  · intro hpoint
    have hcoordinates :=
      (BoxIntegral.unitPartition.mem_smul_span_iff).mp hpoint
    have hexists : ∀ axis : Fin 3, ∃ value : ℤ,
        (value : ℝ) = (N : ℝ) * point axis := by
      intro axis
      exact Set.mem_range.mp (hcoordinates axis)
    classical
    choose label hlabel using hexists
    refine ⟨label, ?_⟩
    have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    funext axis
    dsimp [integerGridPoint]
    apply (div_eq_iff hNR).mpr
    nlinarith only [hlabel axis]
  · rintro ⟨label, rfl⟩
    exact integer_grid_point_mem N label

/-- Counting scaled grid points in any region is the same as counting their
integer labels, with no lost or duplicated labels. -/
theorem scaled_grid_count_eq_integer_labels (N : ℕ) (hN : N ≠ 0)
    (region : Set (Fin 3 → ℝ)) :
    Nat.card (↑(region ∩
      (N : ℝ)⁻¹ • (↑(Submodule.span ℤ
        (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ))) : Type) =
      Set.ncard {label : Fin 3 → ℤ | integerGridPoint N label ∈ region} := by
  have hset : region ∩
      (N : ℝ)⁻¹ • (↑(Submodule.span ℤ
        (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) =
      integerGridPoint N ''
        {label : Fin 3 → ℤ | integerGridPoint N label ∈ region} := by
    rw [@scaled_integer_grid_eq_range N ⟨hN⟩]
    ext point
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hregion, ⟨label, rfl⟩⟩
      exact ⟨label, hregion, rfl⟩
    · rintro ⟨label, hregion, rfl⟩
      exact ⟨hregion, ⟨label, rfl⟩⟩
  change (region ∩
    (N : ℝ)⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ))).ncard = _
  rw [hset, Set.ncard_image_of_injective _ (integer_grid_point_injective N hN)]

end
end WeylC19
