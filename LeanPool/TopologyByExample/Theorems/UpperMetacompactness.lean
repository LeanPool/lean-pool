/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies

/-!
# Countable metacompactness in linear upper topologies

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

/-- A countably metacompact linear upper topology is countably compact. -/
theorem countablyCompactSpace_of_upper_of_countablyMetacompact
    {X : Type*} [LinearOrder X] [TopologicalSpace X] [Topology.IsUpper X]
    [CountablyMetacompactSpace X] : CountablyCompactSpace X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl h => infer_instance
  | inr h =>
    obtain ⟨p⟩ := h
    refine ⟨isCountablyCompact_iff_countable_open_cover'.2 fun U hUo hU ↦ ?_⟩
    obtain ⟨V, hVo, hV, hpf, href⟩ := CountablyMetacompactSpace.pointFinite_refinement
      (range U) (countable_range U) (forall_mem_range.2 hUo)
      (by rw [sUnion_range]; exact univ_subset_iff.1 hU)
    have hsub (v : V) : ∃ i, (v : Set X) ⊆ U i := by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := href v v.property
      exact ⟨i, hi⟩
    choose f hf using hsub
    refine ⟨f '' {v : V | p ∈ (v : Set X)}, (hpf p).image f, fun x _ ↦ ?_⟩
    obtain ⟨v, hv, hmin⟩ := mem_sUnion.1 (hV ▸ mem_univ (min x p))
    have hupper := Topology.IsUpper.isUpperSet_of_isOpen (hVo v hv)
    exact mem_iUnion₂.2 ⟨f ⟨v, hv⟩, mem_image_of_mem f (hupper (min_le_right x p) hmin),
      hf ⟨v, hv⟩ (hupper (min_le_left x p) hmin)⟩

/-- A countably coinitial nonempty linear order with no least element
has a right order topology that fails countable metacompactness. -/
theorem RightOrderTopologies.not_countablyMetacompact_of_countableCoinitial
    {X : Type*} [LinearOrder X] [Nonempty X] [NoMinOrder X]
    (h : ∃ s : Set X, s.Countable ∧ ∀ x, ∃ y ∈ s, y ≤ x) :
    ¬ CountablyMetacompactSpace (Topology.WithUpper X) := by
  intro hm
  exact RightOrderTopologies.not_countablyCompactSpace h
    countablyCompactSpace_of_upper_of_countablyMetacompact

end TopologyByExample
