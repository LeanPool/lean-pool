/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.FiniteEdgeWeights
public import LeanPool.WhitneyTwoIsomorphism.Reseaux.ForestEnumeration

/-! # Weighted forest enumeration — IX.J.2 -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

open scoped BigOperators Matrix

namespace Theorie.Reseaux

section WeightedEnumeration

variable {V E R S : Type*}

section Enumeration

variable [Fintype E] [DecidableEq E]
variable [CommSemiring R]

/-- Weighted sum over the historical rooted spanning forest family. -/
noncomputable def Network.weightedRootedForestSum (G : Network V E)
    (B : Finset V) (c : E → R) : R :=
  ∑ A ∈ G.rootedSpanningForests B, edgeSetWeight c A

/-- Weighted sum over the historical spanning tree family. -/
noncomputable def Network.weightedSpanningTreeSum (G : Network V E)
    (b : V) (c : E → R) : R :=
  ∑ A ∈ G.spanningTrees b, edgeSetWeight c A

theorem Network.weightedSpanningTreeSum_eq_rootedForestSum
    (G : Network V E) (b : V) (c : E → R) :
    G.weightedSpanningTreeSum b c = G.weightedRootedForestSum {b} c := rfl

@[simp] theorem Network.weightedRootedForestSum_one
    (G : Network V E) (B : Finset V) :
    G.weightedRootedForestSum B (fun _ => (1 : R)) =
      ((G.rootedSpanningForests B).card : R) := by
  simp [Network.weightedRootedForestSum]

@[simp] theorem Network.weightedSpanningTreeSum_one
    (G : Network V E) (b : V) :
    G.weightedSpanningTreeSum b (fun _ => (1 : R)) =
      ((G.spanningTrees b).card : R) := by
  simp [Network.weightedSpanningTreeSum]

theorem Network.weightedRootedForestSum_map [CommSemiring S]
    (G : Network V E) (B : Finset V) (f : R →+* S) (c : E → R) :
    f (G.weightedRootedForestSum B c) =
      G.weightedRootedForestSum B (fun e => f (c e)) := by
  simp [Network.weightedRootedForestSum, map_sum, edgeSetWeight_map]

theorem Network.weightedSpanningTreeSum_map [CommSemiring S]
    (G : Network V E) (b : V) (f : R →+* S) (c : E → R) :
    f (G.weightedSpanningTreeSum b c) =
      G.weightedSpanningTreeSum b (fun e => f (c e)) := by
  simp [Network.weightedSpanningTreeSum, map_sum, edgeSetWeight_map]

theorem Network.weightedSpanningTreeSum_root_independent
    (G : Network V E) (a b : V) (c : E → R) :
    G.weightedSpanningTreeSum a c = G.weightedSpanningTreeSum b c := by
  unfold Network.weightedSpanningTreeSum
  rw [G.spanningTrees_eq a b]

end Enumeration

end WeightedEnumeration

section SelectionSums

variable {V E R : Type*} [Fintype V] [DecidableEq V]
variable [Fintype E] [DecidableEq E] [CommSemiring R]

/-- Forgetting the cardinality certificate preserves the weighted sum. -/
theorem Network.sum_rootedEdgeSelections_weight_eq_rootedForestSum
    (G : Network V E) (B : Finset V) (c : E → R) :
    (∑ s ∈ G.rootedEdgeSelections B, edgeSetWeight c s.val) =
      G.weightedRootedForestSum B c := by
  classical
  unfold Network.weightedRootedForestSum
  apply Finset.sum_bij (fun s _ => s.val)
  · intro s hs
    apply (G.mem_rootedSpanningForests B s.val).mpr
    apply ((G.restrictEdges s.val).isRootedForest_iff_reachesBoundary_card B).mpr
    refine ⟨?_, ?_⟩
    · simpa [Network.rootedEdgeSelections] using hs
    · rw [Fintype.card_coe]
      exact s.property
  · intro s _ t _ hst
    exact Subtype.ext hst
  · intro S hS
    have h := ((G.restrictEdges S).isRootedForest_iff_reachesBoundary_card B).mp
      ((G.mem_rootedSpanningForests B S).mp hS)
    have hc := h.2
    rw [Fintype.card_coe] at hc
    refine ⟨⟨S, hc⟩, ?_, rfl⟩
    simpa [Network.rootedEdgeSelections] using h.1
  · intros
    rfl

end SelectionSums

end Theorie.Reseaux
