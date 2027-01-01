/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19WeylLaw.RealRadiusCount

/-!
# Real-scale integer-label bridge

Mathlib's real-radius lattice theorem counts scaled grid points. The C19
comparison spectrum counts integer Fourier labels. These are the same
points with no multiplicity loss at every nonzero real grid scale.
-/

@[expose] public section

namespace WeylC19

open Pointwise
noncomputable section

/-- The real-scale version of Mathlib's canonical grid membership test. -/
theorem real_grid_mem_iff (r : ℝ) (hr : r ≠ 0)
    (point : Fin 3 → ℝ) :
    point ∈ r⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) ↔
      ∀ axis : Fin 3, r * point axis ∈
        Set.range (algebraMap ℤ ℝ) := by
  rw [Set.mem_inv_smul_set_iff₀ hr]
  change r • point ∈ Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3))) ↔ _
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr, Pi.smul_apply, smul_eq_mul]

/-- Map one integer triple to its real-grid point. -/
def realGridPoint (r : ℝ) (label : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun axis => (label axis : ℝ) / r

theorem real_grid_point_injective (r : ℝ) (hr : r ≠ 0) :
    Function.Injective (realGridPoint r) := by
  intro first second heq
  funext axis
  have hcoord := congrFun heq axis
  have hcast : ((first axis : ℤ) : ℝ) = ((second axis : ℤ) : ℝ) :=
    (div_left_inj₀ hr).mp hcoord
  exact_mod_cast hcast

theorem real_grid_point_mem (r : ℝ) (hr : r ≠ 0)
    (label : Fin 3 → ℤ) :
    realGridPoint r label ∈ r⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) := by
  apply (real_grid_mem_iff r hr _).mpr
  intro axis
  refine ⟨label axis, ?_⟩
  change (label axis : ℝ) = r * ((label axis : ℝ) / r)
  field_simp [hr]

theorem real_scaled_grid_eq_range (r : ℝ) (hr : r ≠ 0) :
    r⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) =
      Set.range (realGridPoint r) := by
  ext point
  constructor
  · intro hpoint
    have hcoordinates := (real_grid_mem_iff r hr point).mp hpoint
    have hexists : ∀ axis : Fin 3, ∃ value : ℤ,
        (value : ℝ) = r * point axis := by
      intro axis
      exact Set.mem_range.mp (hcoordinates axis)
    classical
    choose label hlabel using hexists
    refine ⟨label, ?_⟩
    funext axis
    dsimp [realGridPoint]
    apply (div_eq_iff hr).mpr
    nlinarith only [hlabel axis]
  · rintro ⟨label, rfl⟩
    exact real_grid_point_mem r hr label

/-- Counting the scaled real grid in a region counts its integer labels once. -/
theorem real_scaled_grid_count_eq_integer_labels (r : ℝ) (hr : r ≠ 0)
    (region : Set (Fin 3 → ℝ)) :
    Nat.card (↑(region ∩ r⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ))) : Type) =
      Set.ncard {label : Fin 3 → ℤ | realGridPoint r label ∈ region} := by
  have hset : region ∩ r⁻¹ • (↑(Submodule.span ℤ
      (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ)) =
      realGridPoint r '' {label : Fin 3 → ℤ | realGridPoint r label ∈ region} := by
    rw [real_scaled_grid_eq_range r hr]
    ext point
    simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hregion, ⟨label, rfl⟩⟩
      exact ⟨label, hregion, rfl⟩
    · rintro ⟨label, hregion, rfl⟩
      exact ⟨hregion, ⟨label, rfl⟩⟩
  change (region ∩ r⁻¹ • (↑(Submodule.span ℤ
    (Set.range (Pi.basisFun ℝ (Fin 3)))) : Set (Fin 3 → ℝ))).ncard = _
  rw [hset, Set.ncard_image_of_injective _ (real_grid_point_injective r hr)]

end
end WeylC19
