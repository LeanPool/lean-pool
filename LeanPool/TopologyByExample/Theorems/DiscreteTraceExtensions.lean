/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountablyMetacompactProducts
public import Mathlib.Topology.Separation.Regular

/-!
# Extending prescribed traces on a closed discrete subspace

Separated neighbourhoods and open envelopes of decreasing closed sets can be chosen with
prescribed traces on a closed discrete subspace. These extensions allow compatible choices in
an adjunction of spaces.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample.PortAdjunction

variable {Y : Type*} [TopologicalSpace Y] {P : Set Y}

/-- Each subset of a closed discrete subspace is closed in the ambient space. -/
theorem isClosed_port_subset [DiscreteTopology P] (hP : IsClosed P) {A : Set Y} (hA : A ⊆ P) :
    IsClosed A := by
  have he : Subtype.val '' (Subtype.val ⁻¹' A : Set P) = A := by
    ext x
    exact ⟨fun ⟨_, hx, he⟩ ↦ he ▸ hx, fun hx ↦ ⟨⟨x, hA hx⟩, hx, rfl⟩⟩
  rw [← he]
  exact hP.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)

/-- In a completely normal space two separated sets have disjoint open neighbourhoods with
prescribed traces on a closed discrete subspace, provided the traces avoid the opposite closures. -/
theorem exists_open_separation_with_traces [CompletelyNormalSpace Y]
    (hP : ∀ s ⊆ P, IsClosed s) {E F S T : Set Y} (hEF : Disjoint (closure E) F)
    (hFE : Disjoint E (closure F)) (hSP : S ⊆ P) (hTP : T ⊆ P)
    (hES : E ∩ P ⊆ S) (hFT : F ∩ P ⊆ T) (hST : Disjoint S T)
    (hSF : Disjoint S (closure F)) (hET : Disjoint (closure E) T) :
    ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ E ⊆ U ∧ F ⊆ V ∧ Disjoint U V ∧
      (∀ p ∈ P, p ∈ U ↔ p ∈ S) ∧ (∀ p ∈ P, p ∈ V ↔ p ∈ T) := by
  have hS := hP _ hSP
  have hT := hP _ hTP
  have h₁ : Disjoint (closure (E ∪ S)) (F ∪ T) := by
    rw [closure_union, hS.closure_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    exact ⟨⟨hEF, hET⟩, hSF.mono_right subset_closure, hST⟩
  have h₂ : Disjoint (E ∪ S) (closure (F ∪ T)) := by
    rw [closure_union, hT.closure_eq, disjoint_union_left, disjoint_union_right,
      disjoint_union_right]
    exact ⟨⟨hFE, hET.mono_left subset_closure⟩, hSF, hST⟩
  obtain ⟨U, V, hU, hV, hEU, hFV, hUV⟩ := separatedNhds_iff_disjoint.2 (completely_normal h₁ h₂)
  refine ⟨U \ (P \ S), V \ (P \ T), hU.sdiff (hP _ sdiff_subset),
    hV.sdiff (hP _ sdiff_subset), ?_, ?_,
    hUV.mono sdiff_subset sdiff_subset, ?_, ?_⟩
  · exact fun x hx ↦ ⟨hEU (Or.inl hx), fun h ↦ h.2 (hES ⟨hx, h.1⟩)⟩
  · exact fun x hx ↦ ⟨hFV (Or.inl hx), fun h ↦ h.2 (hFT ⟨hx, h.1⟩)⟩
  · intro p hp
    exact ⟨fun h ↦ by_contra fun hs ↦ h.2 ⟨hp, hs⟩,
      fun hs ↦ ⟨hEU (Or.inr hs), fun h ↦ h.2 hs⟩⟩
  · intro p hp
    exact ⟨fun h ↦ by_contra fun ht ↦ h.2 ⟨hp, ht⟩,
      fun ht ↦ ⟨hFV (Or.inr ht), fun h ↦ h.2 ht⟩⟩

/-- A decreasing sequence of closed sets with empty intersection has decreasing open envelopes
with empty intersection in a countably metacompact space. -/
theorem exists_antitone_open_envelopes [CountablyMetacompactSpace Y] (F : ℕ → Set Y)
    (hF : ∀ n, IsClosed (F n)) (hm : Antitone F) (hi : (⋂ n, F n) = ∅) :
    ∃ G : ℕ → Set Y, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ Antitone G ∧
      (⋂ n, G n) = ∅ := by
  obtain ⟨U, hU, hFU, hiU⟩ := exists_open_supersets_of_countablyMetacompactSpace F hF hm hi
  refine ⟨fun n ↦ ⋂ i ∈ Finset.range (n + 1), U i,
    fun n ↦ isOpen_biInter_finset fun i _ ↦ hU i, ?_, ?_, ?_⟩
  · exact fun n x hx ↦ mem_iInter₂.mpr fun i hi ↦ hFU i (hm (by simpa using hi) hx)
  · intro m n h x hx
    exact mem_iInter₂.mpr fun i hi ↦ mem_iInter₂.mp hx i
      (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le (by omega)))
  · apply eq_empty_of_forall_notMem
    intro x hx
    have h : x ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦
      mem_iInter₂.mp (mem_iInter.mp hx n) n (by simp)
    simp only [hiU, notMem_empty] at h

/-- Open envelopes with a prescribed decreasing null sequence of port traces. -/
theorem exists_open_envelopes_with_traces [CountablyMetacompactSpace Y]
    (hP : ∀ s ⊆ P, IsClosed s) (F S : ℕ → Set Y) (hF : ∀ n, IsClosed (F n)) (hFm : Antitone F)
    (hFi : (⋂ n, F n) = ∅) (hSP : ∀ n, S n ⊆ P) (hFS : ∀ n, F n ∩ P ⊆ S n)
    (hSm : Antitone S) (hSi : (⋂ n, S n) = ∅) :
    ∃ U : ℕ → Set Y, (∀ n, IsOpen (U n)) ∧ (∀ n, F n ⊆ U n) ∧ (⋂ n, U n) = ∅ ∧
      ∀ n p, p ∈ P → (p ∈ U n ↔ p ∈ S n) := by
  let K n := F n ∪ S n
  have hKi : (⋂ n, K n) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    by_cases hp : x ∈ P
    · have h : x ∈ ⋂ n, S n := mem_iInter.mpr fun n ↦
        (mem_iInter.mp hx n).elim (fun hf ↦ hFS n ⟨hf, hp⟩) id
      simp [hSi] at h
    · have h : x ∈ ⋂ n, F n := mem_iInter.mpr fun n ↦
        (mem_iInter.mp hx n).resolve_right (fun hs ↦ hp (hSP n hs))
      simp [hFi] at h
  obtain ⟨V, hV, hKV, hiV⟩ := exists_open_supersets_of_countablyMetacompactSpace K
    (fun n ↦ (hF n).union (hP _ (hSP n)))
    (fun _ _ h ↦ union_subset_union (hFm h) (hSm h)) hKi
  refine ⟨fun n ↦ V n \ (P \ S n), fun n ↦ (hV n).sdiff (hP _ sdiff_subset),
    ?_, ?_, ?_⟩
  · exact fun n x hx ↦ ⟨hKV n (Or.inl hx), fun h ↦ h.2 (hFS n ⟨hx, h.1⟩)⟩
  · apply eq_empty_of_forall_notMem
    intro x hx
    have h : x ∈ ⋂ n, V n := mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1
    simp [hiV] at h
  · intro n p hp
    exact ⟨fun h ↦ by_contra fun hs ↦ h.2 ⟨hp, hs⟩,
      fun hs ↦ ⟨hKV n (Or.inr hs), fun h ↦ h.2 hs⟩⟩

end TopologyByExample.PortAdjunction
