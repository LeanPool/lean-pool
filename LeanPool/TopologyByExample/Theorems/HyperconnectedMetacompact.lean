/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.GDelta.Basic

/-!
# Point-finite covers of nonmeagre hyperconnected spaces

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- In a nonmeagre hyperconnected space, a point-finite open family has only finitely
many nonempty members. -/
theorem finite_nonempty_of_pointFinite_of_nonmeagre {X : Type*} [TopologicalSpace X]
    [PreirreducibleSpace X] (hcat : ¬ IsMeagre (univ : Set X))
    (V : Set (Set X)) (hVo : ∀ v ∈ V, IsOpen v)
    (hpf : ∀ x, {v : V | x ∈ (v : Set X)}.Finite) :
    {v : V | (v : Set X).Nonempty}.Finite := by
  classical
  by_contra hinf
  obtain ⟨f, hf⟩ := Set.Infinite.natEmbedding _ hinf
  let g : ℕ → V := fun n ↦ (f n).val
  have hg : Function.Injective g := fun i j h ↦ hf (Subtype.ext h)
  have hmeagre (n : ℕ) : IsMeagre ((g n : Set X)ᶜ) :=
    (isClosed_compl_and_isNowhereDense_compl.mpr
      ⟨hVo _ (g n).property, (hVo _ (g n).property).dense (f n).property⟩).2.isMeagre
  apply hcat
  apply (isMeagre_iUnion hmeagre).mono
  intro x _
  have hfin : {n | x ∈ (g n : Set X)}.Finite := (hpf x).preimage hg.injOn
  obtain ⟨n, hn⟩ := hfin.exists_notMem
  exact mem_iUnion.mpr ⟨n, hn⟩

/-- Countable metacompactness forces countable compactness in a nonmeagre
hyperconnected space. -/
theorem countablyCompactSpace_of_countablyMetacompact_of_nonmeagre
    {X : Type*} [TopologicalSpace X] [PreirreducibleSpace X]
    [CountablyMetacompactSpace X] (hcat : ¬ IsMeagre (univ : Set X)) :
    CountablyCompactSpace X := by
  classical
  refine ⟨isCountablyCompact_iff_countable_open_cover'.mpr fun U hUo hU ↦ ?_⟩
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := CountablyMetacompactSpace.pointFinite_refinement
    (range U) (countable_range U) (forall_mem_range.mpr hUo)
    (by rw [sUnion_range]; exact univ_subset_iff.mp hU)
  have hvu : ∀ v : V, ∃ i, (v : Set X) ⊆ U i := by
    intro v
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hVU v v.property
    exact ⟨i, hi⟩
  choose f hf using hvu
  have hfin := finite_nonempty_of_pointFinite_of_nonmeagre hcat V hVo hVf
  refine ⟨f '' {v : V | (v : Set X).Nonempty}, hfin.image f, ?_⟩
  intro x _
  obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (hV ▸ mem_univ x)
  exact mem_iUnion₂.mpr ⟨f ⟨v, hv⟩, mem_image_of_mem f ⟨x, hxv⟩, hf ⟨v, hv⟩ hxv⟩

end TopologyByExample
