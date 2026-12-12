/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Metacompactness

/-!
# Countable closed covers by countably compact sets

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Set Topology
namespace TopologyByExample

/-- A countable closed cover by countably compact sets gives countable metacompactness. -/
theorem countablyMetacompactSpace_of_closed_countablyCompact_cover
    {X : Type*} [TopologicalSpace X] (F : ℕ → Set X)
    (hFc : ∀ n, IsClosed (F n)) (hFk : ∀ n, IsCountablyCompact (F n))
    (hF : ⋃ n, F n = univ) : CountablyMetacompactSpace X := by
  classical
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  let : Countable U := hUc.to_subtype
  have hex (n : ℕ) : ∃ t : Finset U, F n ⊆ ⋃ u ∈ t, (u : Set X) := by
    apply (hFk n).elim_finite_subcover (fun u : U ↦ hUo u u.property)
    intro x _
    obtain ⟨u, hu, hx⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ x)
    exact mem_iUnion.2 ⟨⟨u, hu⟩, hx⟩
  choose t ht using hex
  let E (n : ℕ) : Set X := ⋃ k ∈ Iio n, F k
  have hE (n : ℕ) : IsClosed (E n) := (finite_Iio n).isClosed_biUnion fun k _ ↦ hFc k
  let v (i : ℕ × U) : Set X := (i.2 : Set X) \ E i.1
  let J : Set (ℕ × U) := {i | i.2 ∈ t i.1}
  refine ⟨v '' J, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact (hUo i.2 i.2.property).sdiff (hE i.1)
  · apply eq_univ_of_forall
    intro x
    have hx : ∃ n, x ∈ F n := mem_iUnion.1 (hF.symm ▸ mem_univ x)
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.1 (ht (Nat.find hx) (Nat.find_spec hx))
    refine mem_sUnion.2 ⟨v (Nat.find hx, u), ⟨(Nat.find hx, u), hu, rfl⟩, hxu, ?_⟩
    intro he
    obtain ⟨k, hklt, hxk⟩ := mem_iUnion₂.1 he
    exact Nat.find_min hx hklt hxk
  · intro x
    obtain ⟨n, hxn⟩ := mem_iUnion.1 (hF.symm ▸ mem_univ x)
    have hfinite : (⋃ k ∈ Iic n, {k} ×ˢ (t k : Set U)).Finite :=
      (finite_Iic n).biUnion fun k _ ↦ (finite_singleton k).prod (t k).finite_toSet
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply (hfinite.image v).subset
    rintro _ ⟨⟨w, i, hi, rfl⟩, hxw, rfl⟩
    have hle : i.1 ≤ n := by
      by_contra hn
      exact hxw.2 (mem_iUnion₂.2 ⟨n, lt_of_not_ge hn, hxn⟩)
    exact ⟨i, mem_iUnion₂.2 ⟨i.1, hle, rfl, hi⟩, rfl⟩
  · rintro _ ⟨i, _, rfl⟩
    exact ⟨i.2, i.2.property, sdiff_subset⟩

end TopologyByExample
