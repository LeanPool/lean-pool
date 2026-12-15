/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Countable metacompactness from an open part and countably compact remainder

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology TopologicalSpace
namespace TopologyByExample

/-- An open countably metacompact part with countably compact complement makes
its ambient space countably metacompact. -/
theorem countablyMetacompactSpace_of_open_of_countablyCompact_compl
    {X : Type*} [TopologicalSpace X] {O : Set X} (hO : IsOpen O)
    [CountablyMetacompactSpace O] (hK : IsCountablyCompact Oᶜ) : CountablyMetacompactSpace X := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  obtain ⟨C, hCU, hCf, hKC⟩ := hK.elim_finite_subcover_image hUc (U := id) hUo
    (by simpa only [id, ← sUnion_eq_biUnion, hU] using (subset_univ Oᶜ))
  have hc : Oᶜ ⊆ ⋃₀ C := by simpa only [id, ← sUnion_eq_biUnion] using hKC
  let e : O → X := Subtype.val
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := CountablyMetacompactSpace.pointFinite_refinement
    (preimage e '' U) (hUc.image _) (by
      rintro _ ⟨u, hu, rfl⟩
      exact (hUo u hu).preimage continuous_subtype_val) (by
      apply eq_univ_of_forall
      intro x
      obtain ⟨u, hu, hxu⟩ := mem_sUnion.mp (hU ▸ mem_univ (e x))
      exact mem_sUnion.mpr ⟨e ⁻¹' u, mem_image_of_mem _ hu, hxu⟩)
  let W : Set (Set X) := C ∪ (image e '' V)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases hw with hw | ⟨v, hv, rfl⟩
    · exact hUo w (hCU hw)
    · exact hO.isOpenEmbedding_subtypeVal.isOpenMap v (hVo v hv)
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ O
    · obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (hV ▸ mem_univ (⟨x, hx⟩ : O))
      exact mem_sUnion.mpr ⟨e '' v, Or.inr ⟨v, hv, rfl⟩, ⟨⟨x, hx⟩, hxv, rfl⟩⟩
    · obtain ⟨c, hcC, hxc⟩ := mem_sUnion.mp (hc hx)
      exact mem_sUnion.mpr ⟨c, Or.inl hcC, hxc⟩
  · intro x
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    by_cases hx : x ∈ O
    · apply (hCf.union (((hVf ⟨x, hx⟩).image Subtype.val).image (image e))).subset
      rintro _ ⟨⟨w, hw⟩, hxw, rfl⟩
      rcases hw with hw | ⟨v, hv, rfl⟩
      · exact Or.inl hw
      · obtain ⟨y, hyv, hyx⟩ := hxw
        have hy : y = (⟨x, hx⟩ : O) := Subtype.ext hyx
        exact Or.inr ⟨v, ⟨⟨v, hv⟩, by simpa [hy] using hyv, rfl⟩, rfl⟩
    · apply hCf.subset
      rintro _ ⟨⟨w, hw⟩, hxw, rfl⟩
      rcases hw with hw | ⟨v, hv, rfl⟩
      · exact hw
      · obtain ⟨y, _, rfl⟩ := hxw
        exact (hx y.property).elim
  · intro w hw
    rcases hw with hw | ⟨v, hv, rfl⟩
    · exact ⟨w, hCU hw, subset_rfl⟩
    · obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVU v hv
      exact ⟨u, hu, image_subset_iff.mpr hvu⟩

end TopologyByExample
