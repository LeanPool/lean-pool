/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Compactness.Compact
public import LeanPool.TopologyByExample.Theorems.ConnectednessExtremes
public import LeanPool.TopologyByExample.Theorems.HasClosedPoint

/-!
# Auxiliary study theorems for ultraconnected spaces with a closed point

* `TopologyByExample.compactSpace_of_ultraconnectedSpace_of_hasClosedPoint`: every ultraconnected
  space that has a closed point is compact.

This file was written by Gemini (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Every ultraconnected space with a closed point is compact. -/
theorem compactSpace_of_ultraconnectedSpace_of_hasClosedPoint
    [UltraconnectedSpace X] [HasClosedPoint X] : CompactSpace X := by
  obtain ⟨p, hp⟩ := HasClosedPoint.exists_isClosed (X := X)
  refine ⟨isCompact_iff_finite_subcover.mpr fun U hUo hcov ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov (mem_univ p))
  refine ⟨{i₀}, fun x _ ↦ ?_⟩
  simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
  by_contra hx
  obtain ⟨z, hzp, hzx⟩ := UltraconnectedSpace.closure_inter_closure_nonempty p x
  rw [hp.closure_eq, mem_singleton_iff] at hzp
  have hsub : closure ({x} : Set X) ⊆ (U i₀)ᶜ :=
    closure_minimal (singleton_subset_iff.mpr hx) (hUo i₀).isClosed_compl
  exact hsub (hzp ▸ hzx) hi₀

end TopologyByExample
