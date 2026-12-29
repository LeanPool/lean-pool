/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.R415.P1.Geometry.RoadMeeting
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Lattice

/-! # Finite forward portions of the actual occurrence sequence -/

@[expose] public noncomputable section

open SimpleGraph AhlbergHoffman.Planar

namespace AhlbergHoffman.Strict.R415.P1

theorem adjacent_forward (R : ParametrizedWalk) (i : ℤ) :
    ∀ k : ℕ, grid.Adj (R.val.1 (i + k)) (R.val.1 (i + (k+1))) := by
  intro k
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using R.property.1 (i+k)

/-- Finite subwalk starting at integer occurrence `i` and traversing `m` edges. -/
def occurrenceWalk (R : ParametrizedWalk) (i : ℤ) (m : ℕ) :
    grid.Walk (R.val.1 i) (R.val.1 (i + m)) :=
  (seqWalk (fun k => R.val.1 (i+k)) (adjacent_forward R i) 0 m).copy
    (by simp only [Nat.cast_zero, add_zero]) (by simp only [zero_add])

theorem occurrenceWalk_length (R : ParametrizedWalk) (i : ℤ) (m : ℕ) :
    (occurrenceWalk R i m).length = m := by
  simp only [occurrenceWalk, Walk.length_copy, length_seqWalk]

theorem occurrenceWalk_getVert (R : ParametrizedWalk) (i : ℤ) (m k : ℕ) (hk : k ≤ m) :
    (occurrenceWalk R i m).getVert k = R.val.1 (i+k) := by
  rw [Walk.getVert_eq_support_getElem _ (by rw [occurrenceWalk_length]; exact hk)]
  simp only [occurrenceWalk, Walk.support_copy, support_seqWalk, List.getElem_map,
    List.getElem_range, zero_add]

/-- The closed edge parameterization includes the terminal vertex at fraction one. -/
theorem walkPoint_on_edge (R : ParametrizedWalk) (i : ℤ) (θ : unitInterval) :
    walkPoint R ((i : ℝ) + θ) =
      (1-(θ : ℝ)) • toPlane (R.val.1 i) + (θ : ℝ) • toPlane (R.val.1 (i+1)) := by
  by_cases hθ : (θ : ℝ) < 1
  · have hf : ⌊(i : ℝ) + θ⌋ = i := Int.floor_eq_iff.mpr
      ⟨by linarith only [θ.property.1], by linarith only [hθ]⟩
    simp only [walkPoint, hf, add_sub_cancel_left]
  · have he : (θ : ℝ) = 1 := le_antisymm θ.property.2 (le_of_not_gt hθ)
    simpa only [he, Int.cast_add, Int.cast_one, sub_self, zero_smul, one_smul, zero_add]
      using walkPoint_int R (i+1)

end AhlbergHoffman.Strict.R415.P1
