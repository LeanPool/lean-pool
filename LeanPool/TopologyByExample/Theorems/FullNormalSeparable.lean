/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.FullNormality
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Separable spaces with point-star refinements are Lindelöf

A countable dense set meets every nonempty member of an open refinement.
The point-star condition assigns an original cover member to each of those
dense points; these countably many original members cover the whole space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- A separable fully T4 space is Lindelöf, without additional separation assumptions. -/
theorem lindelofSpace_of_separableSpace_of_fullyT4Space {X : Type*}
    [TopologicalSpace X] [SeparableSpace X] [FullyT4Space X] : LindelofSpace X := by
  classical
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  refine ⟨isLindelof_of_countable_subcover fun U hUo hU ↦ ?_⟩
  obtain ⟨V, hVo, hV, hstar⟩ := FullyT4Space.pointStar_refinement (range U)
    (forall_mem_range.2 hUo) (by rw [sUnion_range]; exact univ_subset_iff.1 hU)
  have hchoice : ∀ x, ∃ i, ∀ v ∈ V, x ∈ v → v ⊆ U i := by
    intro x
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hstar x
    exact ⟨i, hi⟩
  choose i hi using hchoice
  refine ⟨i '' D, hDc.image i, ?_⟩
  intro x _
  obtain ⟨v, hv, hx⟩ := mem_sUnion.1 (hV.symm ▸ mem_univ x)
  obtain ⟨d, hdv, hdD⟩ := hDd.inter_open_nonempty v (hVo v hv) ⟨x, hx⟩
  exact mem_iUnion₂.2 ⟨i d, mem_image_of_mem i hdD, hi d v hv hdv hx⟩

end TopologyByExample
