/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.OrderedCCC
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.T5

/-!
# Covering and local connectedness in complete ccc orders

Countable cofinal and coinitial sets give a countable covering by compact
closed intervals. Completeness and order density make open intervals connected,
so they also give connected local bases. These facts apply to complete dense
Suslin lines without adding any topological profile to their existence hypothesis.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

variable {X : Type*} [LinearOrder X] [DenselyOrdered X]
  [TopologicalSpace X] [OrderTopology X] [NoMinOrder X] [NoMaxOrder X]

/-- Compact intervals and the ccc give sigma compactness in a dense endpoint-free order. -/
theorem sigmaCompactSpace_of_ccc_order [CompactIccSpace X]
    (hccc : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) : SigmaCompactSpace X := by
  obtain ⟨R, hRc, hR⟩ := exists_countable_cofinal_of_ccc hccc
  obtain ⟨L, hLc, hL⟩ := exists_countable_cofinal_of_ccc (X := Xᵒᵈ) hccc
  let : Countable R := hRc.to_subtype
  let : Countable L := hLc.to_subtype
  let K (p : L × R) : Set X := Icc p.1.val p.2.val
  have hc : IsSigmaCompact (⋃ p, K p) :=
    isSigmaCompact_iUnion_of_isCompact K (fun _ ↦ isCompact_Icc)
  have he : (⋃ p, K p) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨l, hl, hlx⟩ := hL x
    obtain ⟨r, hr, hxr⟩ := hR x
    exact mem_iUnion.mpr ⟨(⟨l, hl⟩, ⟨r, hr⟩), hlx, hxr⟩
  exact isSigmaCompact_univ_iff.mp (he ▸ hc)

/-- Dense complete linear orders have connected open neighbourhood bases. -/
theorem locallyConnectedSpace_of_complete_dense_order (Y : Type*)
    [ConditionallyCompleteLinearOrder Y] [DenselyOrdered Y] [TopologicalSpace Y]
    [OrderTopology Y] [NoMinOrder Y] [NoMaxOrder Y] : LocallyConnectedSpace Y := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  obtain ⟨a, b, ⟨hax, hxb⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  exact ⟨Ioo a b, Ioo_mem_nhds hax hxb,
    isPreconnected_Ioo, hsub⟩

end TopologyByExample
