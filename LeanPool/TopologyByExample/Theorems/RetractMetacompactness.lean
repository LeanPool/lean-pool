/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Point-finite refinements on continuous retracts and product factors

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def HasPointFiniteOpenRefinement (U : Set (Set X)) : Prop :=
  ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v) ∧ ⋃₀ V = univ ∧
    (∀ x, {v : V | x ∈ (v : Set X)}.Finite) ∧ ∀ v ∈ V, ∃ u ∈ U, v ⊆ u

private theorem refinement_of_retract {s : Y → X} {r : X → Y}
    (hs : Continuous s) (hr : Continuous r) (hrs : Function.LeftInverse r s)
    (U : Set (Set Y)) (hUo : ∀ u ∈ U, IsOpen u) (hU : ⋃₀ U = univ)
    (href : (∀ u ∈ (preimage r) '' U, IsOpen u) → ⋃₀ (preimage r '' U) = univ →
      HasPointFiniteOpenRefinement (preimage r '' U)) : HasPointFiniteOpenRefinement U := by
  obtain ⟨V, hVo, hV, hpf, hVU⟩ := href
    (fun _ ⟨u, hu, he⟩ ↦ he ▸ (hUo u hu).preimage hr) (eq_univ_of_forall fun x ↦ by
      obtain ⟨u, hu, hx⟩ := mem_sUnion.1 (hU ▸ mem_univ (r x))
      exact mem_sUnion.2 ⟨_, mem_image_of_mem _ hu, hx⟩)
  refine ⟨preimage s '' V, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact (hVo v hv).preimage hs
  · refine eq_univ_of_forall fun y ↦ ?_
    obtain ⟨v, hv, hy⟩ := mem_sUnion.1 (hV ▸ mem_univ (s y))
    exact mem_sUnion.2 ⟨_, mem_image_of_mem _ hv, hy⟩
  · intro y
    apply Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply ((hpf (s y)).image (fun v : V ↦ s ⁻¹' (v : Set X))).subset
    rintro _ ⟨⟨_, v, hv, rfl⟩, hy, rfl⟩
    exact ⟨⟨v, hv⟩, hy, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, hvu⟩ := hVU v hv
    exact ⟨u, hu, fun y hy ↦ hrs y ▸ hvu hy⟩

/-- Metacompactness passes to a continuous retract. -/
theorem metacompactSpace_of_retract [h : MetacompactSpace X] {s : Y → X} {r : X → Y}
    (hs : Continuous s) (hr : Continuous r) (hrs : Function.LeftInverse r s) : MetacompactSpace Y :=
  ⟨fun U hUo hU ↦ refinement_of_retract hs hr hrs U hUo hU (h.pointFinite_refinement _)⟩

/-- Countable metacompactness passes to a continuous retract. -/
theorem countablyMetacompactSpace_of_retract [h : CountablyMetacompactSpace X]
    {s : Y → X} {r : X → Y} (hs : Continuous s) (hr : Continuous r)
    (hrs : Function.LeftInverse r s) : CountablyMetacompactSpace Y :=
  ⟨fun U hc hUo hU ↦ refinement_of_retract hs hr hrs U hUo hU
    (h.pointFinite_refinement _ (hc.image _))⟩

/-- The first factor of a metacompact product is metacompact if the other factor is nonempty. -/
theorem metacompactSpace_of_prod_left [Nonempty Y] (h : MetacompactSpace (X × Y)) :
    MetacompactSpace X :=
  metacompactSpace_of_retract (s := fun x ↦ (x, Classical.arbitrary Y))
    (continuous_id.prodMk continuous_const) continuous_fst (fun _ ↦ rfl)

/-- The second factor of a metacompact product is metacompact if the other factor is nonempty. -/
theorem metacompactSpace_of_prod_right [Nonempty X] (h : MetacompactSpace (X × Y)) :
    MetacompactSpace Y :=
  metacompactSpace_of_retract (s := fun y ↦ (Classical.arbitrary X, y))
    (continuous_const.prodMk continuous_id) continuous_snd (fun _ ↦ rfl)

/-- Countable metacompactness passes to the first factor if the second is nonempty. -/
theorem countablyMetacompactSpace_of_prod_left [Nonempty Y]
    (h : CountablyMetacompactSpace (X × Y)) : CountablyMetacompactSpace X :=
  countablyMetacompactSpace_of_retract (s := fun x ↦ (x, Classical.arbitrary Y))
    (continuous_id.prodMk continuous_const) continuous_fst (fun _ ↦ rfl)

/-- Countable metacompactness passes to the second factor if the first is nonempty. -/
theorem countablyMetacompactSpace_of_prod_right [Nonempty X]
    (h : CountablyMetacompactSpace (X × Y)) : CountablyMetacompactSpace Y :=
  countablyMetacompactSpace_of_retract (s := fun y ↦ (Classical.arbitrary X, y))
    (continuous_const.prodMk continuous_id) continuous_snd (fun _ ↦ rfl)

end TopologyByExample
