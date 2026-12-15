/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import Mathlib.Topology.ExtremallyDisconnected
public import Mathlib.Topology.DenseEmbedding

/-!
# Two properties inherited by dense subspaces

The countable chain condition and extremal disconnectedness pass to dense
subspaces. Open extensions of disjoint relative open sets remain disjoint,
since an open intersection would meet the dense subspace.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology

namespace TopologyByExample

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

/-- The countable chain condition passes to a dense subspace. -/
theorem ccc_of_isDenseInducing (hf : IsDenseInducing f)
    (hY : ∀ S : Set (Set Y), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable) :
    ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) →
      S.PairwiseDisjoint id → S.Countable := by
  classical
  intro S hS hd
  choose U hU hpre using fun s : S ↦ hf.isInducing.isOpen_iff.1 (hS s.val s.property).1
  have hne (s : S) : (U s).Nonempty := by
    obtain ⟨x, hx⟩ := (hS s.val s.property).2
    exact ⟨f x, by simpa only [← hpre s, mem_preimage] using hx⟩
  have hinj : Function.Injective U := by
    intro s t he
    apply Subtype.ext
    rw [← hpre s, ← hpre t, he]
  have hdisj : Pairwise (fun s t : S ↦ Disjoint (U s) (U t)) := by
    intro s t hst
    apply disjoint_iff_inter_eq_empty.2
    apply eq_empty_iff_forall_notMem.2
    intro y hy
    obtain ⟨x, hx⟩ := hf.dense.exists_mem_open ((hU s).inter (hU t)) ⟨y, hy⟩
    exact disjoint_left.1 (hd s.property t.property (fun h ↦ hst (Subtype.ext h)))
      (by simpa only [← hpre s, id_eq, mem_preimage] using hx.1)
      (by simpa only [← hpre t, id_eq, mem_preimage] using hx.2)
  have hc := hY (range U) (by
    rintro _ ⟨s, rfl⟩
    exact ⟨hU s, hne s⟩) (by
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    exact hdisj (fun he ↦ hst (he ▸ rfl)))
  have hc' : (univ : Set S).Countable :=
    countable_of_injective_of_countable_image hinj.injOn (by simpa using hc)
  have : Countable S := countable_univ_iff.1 hc'
  exact to_countable S

/-- Extremal disconnectedness passes to a dense subspace. -/
theorem extremallyDisconnected_of_isDenseInducing (hf : IsDenseInducing f)
    [ExtremallyDisconnected Y] : ExtremallyDisconnected X where
  open_closure U hU := by
    obtain ⟨V, hV, rfl⟩ := hf.isInducing.isOpen_iff.1 hU
    have he : closure (f '' (f ⁻¹' V)) = closure V := by
      apply le_antisymm (closure_mono (image_preimage_subset _ _))
      exact closure_minimal (hf.dense.subset_closure_image_preimage_of_isOpen hV) isClosed_closure
    rw [hf.isInducing.closure_eq_preimage_closure_image, he]
    exact (ExtremallyDisconnected.open_closure V hV).preimage hf.continuous

end TopologyByExample
