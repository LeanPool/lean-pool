/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
import Mathlib.Data.Finset.Powerset

/-! Mass bounds for fractional covers and finiteness of the crossing support family. -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

private theorem fracCoverMass_zero_mem_lowerBounds (V : Finset (Vertex 1))
    (fam : Set (Finset (Vertex 1))) :
    0 ∈ lowerBounds {m : ℝ | ∃ a : Vertex 1 → ℝ, IsFracVertexCover V fam a ∧ m = ∑ x ∈ V, a x} := by
  rintro _ ⟨a, ha, rfl⟩
  exact Finset.sum_nonneg fun x _ => ha.1 x

theorem fracCoverMass_le (V : Finset (Vertex 1)) (fam : Set (Finset (Vertex 1)))
    {A : Vertex 1 → ℝ} (hA : IsFracVertexCover V fam A) :
    fracCoverMass V fam ≤ ∑ x ∈ V, A x :=
  csInf_le ⟨0, fracCoverMass_zero_mem_lowerBounds V fam⟩ ⟨A, hA, rfl⟩

/-- The infimum is nonnegative, including when there are no feasible covers. -/
theorem fracCoverMass_nonneg (V : Finset (Vertex 1)) (fam : Set (Finset (Vertex 1))) :
    0 ≤ fracCoverMass V fam := by
  unfold fracCoverMass
  let masses : Set ℝ := {m | ∃ a : Vertex 1 → ℝ, IsFracVertexCover V fam a ∧ m = ∑ x ∈ V, a x}
  change 0 ≤ sInf masses
  rcases masses.eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h (fracCoverMass_zero_mem_lowerBounds V fam)

/-- Unit weight on the allowed vertices covers every nonempty support contained there. -/
theorem isFracVertexCover_indicator (V : Finset (Vertex 1)) (fam : Set (Finset (Vertex 1)))
    (h : ∀ U ∈ fam, U.Nonempty ∧ U ⊆ V) :
    IsFracVertexCover V fam ((V : Set (Vertex 1)).indicator 1) := by
  have hnonneg (x : Vertex 1) : 0 ≤ (V : Set (Vertex 1)).indicator (1 : Vertex 1 → ℝ) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  refine ⟨hnonneg, fun x hx => Set.indicator_of_notMem hx _, ?_⟩
  intro U hU
  obtain ⟨⟨x, hx⟩, hsub⟩ := h U hU
  have hval : (V : Set (Vertex 1)).indicator (1 : Vertex 1 → ℝ) x = 1 :=
    Set.indicator_of_mem (hsub hx) _
  rw [← hval]
  exact Finset.single_le_sum (fun y _ => hnonneg y) hx

theorem crossingSupports_subset (ℓ : Vertex 1 → ℝ) (ω : Config 1) (a : ℤ) (s : ℕ) (I : Set ℤ)
    (V : Finset (Vertex 1)) (L : ℝ) :
    ∀ U ∈ crossingSupports ℓ ω a s I V L, U.Nonempty ∧ U ⊆ V := by
  rintro U ⟨x, y, π, _, _, _, _, _, hsub, _, rfl⟩
  exact ⟨⟨x, List.mem_toFinset.mpr π.start_mem_support⟩, hsub⟩

/-- The support family is contained in the powerset of the allowed vertices. -/
theorem crossingSupports_finite (ℓ : Vertex 1 → ℝ) (ω : Config 1) (a : ℤ) (s : ℕ)
    (I : Set ℤ) (V : Finset (Vertex 1)) (L : ℝ) :
    (crossingSupports ℓ ω a s I V L).Finite :=
  V.powerset.finite_toSet.subset fun U hU =>
    Finset.mem_powerset.mpr (crossingSupports_subset ℓ ω a s I V L U hU).2

end FPPCurvature
