/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Cover
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.CoverAPI
import LeanPool.FPPFluctuations.Curvature.Profile.Flow.Packing
import LeanPool.FPPFluctuations.Curvature.Profile.LpDual.Duality

/-! The fractional cover alternative for strip crossings. -/

public section

open CurvatureVariance FPPLattice MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

/-- k:dual (pl:2682–2690): LP duality and flow integrality, deterministic. -/
theorem exists_fracVertexCover_lt_of_not_disjoint_crossings (ℓ : Vertex 1 → ℝ)
    (hℓ : ∀ z z' : Vertex 1, ℓ (z + z') = ℓ z + ℓ z') (ω : Config 1) (a : ℤ) (s : ℕ) (hs : 1 ≤ s)
    (I : Set ℤ) (V : Finset (Vertex 1)) (k : ℕ) (hk : 1 ≤ k) (H : ℝ)
    (hno : ¬ ∃ (x y : Fin k → Vertex 1) (π : ∀ i, (latticeGraph 1).Walk (x i) (y i)),
        (∀ i, (π i).IsPath ∧ IsStripWalk a (a + s) (π i) ∧ (x i).1 = a ∧ (x i).2 0 ∈ I ∧
          (y i).1 = a + s ∧ (π i).support.toFinset ⊆ V) ∧
        Pairwise (fun i j => Disjoint (π i).support.toFinset (π j).support.toFinset) ∧
        ∑ i, ((walkCost ω (π i) : ℝ) - ℓ (y i - x i)) ≤ k * H) :
    ∃ A : Vertex 1 → ℝ, IsFracVertexCover V (crossingSupports ℓ ω a s I V H) A ∧
      ∑ x ∈ V, A x < k := by
  classical
  let S := crossingSupports ℓ ω a s I V H
  let fin := crossingSupports_finite ℓ ω a s I V H
  let fam := fin.toFinset
  have he : (fam : Set (Finset (Vertex 1))) = S := fin.coe_toFinset
  have hsub : (fam : Set (Finset (Vertex 1))) ⊆ S := he.le
  rcases exists_fracVertexCover_lt_or_packing V fam
      (fun U hU => crossingSupports_subset ℓ ω a s I V H U (hsub hU)) k with h | h
  · rw [he] at h
    exact h
  · obtain ⟨w, hw, hcap, hkw⟩ := h
    exact (hno (exists_disjoint_crossings_of_fractional_packing ℓ hℓ ω a s hs I V H fam
      hsub w hw hcap k hk hkw)).elim

end FPPCurvature
