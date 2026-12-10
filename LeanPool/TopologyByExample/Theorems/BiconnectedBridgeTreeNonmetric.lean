/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.BiconnectedBridgeTreeBasic

/-!
# A closed copy of the bridge in the tree

The bridge attached to a seed point is closed and embedded. Its ultrafilter subspace
therefore obstructs first countability of the tree.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TopologyByExample.BiconnectedBridge

namespace TopologyByExample.BiconnectedBridgeTree

variable {B : Type}

/-- A bridge attached to a seed point has pairwise distinct images of its points. -/
theorem injective_copy_base (b : B) : Function.Injective (copy (base b)) := by
  intro x y h
  rcases bridge_cases x with rfl | ⟨n, rfl⟩ | ⟨p, rfl⟩ <;>
    rcases bridge_cases y with rfl | ⟨m, rfl⟩ | ⟨q, rfl⟩ <;>
    simp only [copy_neg, copy_ord, copy_topPt, reduceCtorEq, apex.injEq, child.injEq,
      true_and] at h <;> first | rfl | cases h; rfl

/-- A bridge attached to a seed point is a closed subspace of the tree. -/
theorem isClosedEmbedding_copy_base [TopologicalSpace B] [T1Space B] (b : B) :
    IsClosedEmbedding (copy (base b)) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (continuous_copy _)
    (injective_copy_base b) ?_
  intro K hK
  rw [isClosed_iff]
  constructor
  · apply Finite.isClosed
    apply (finite_singleton b).subset
    rintro a ⟨x,hx,h⟩
    rcases bridge_cases x with rfl | ⟨n,rfl⟩ | ⟨z,rfl⟩ <;> simpa using h.symm
  · intro w
    by_cases hw : w = base b
    · subst w
      rwa [preimage_image_eq _ (injective_copy_base b)]
    · apply isClosed_of_subset_ports
      rintro x ⟨y,hy,h⟩
      rcases bridge_cases x with rfl | ⟨n,rfl⟩ | ⟨z,rfl⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_range_self n)
      · rcases bridge_cases y with rfl | ⟨n,rfl⟩ | ⟨q,rfl⟩
        · simp at h
        · simp at h
        · simp only [copy_ord, child.injEq] at h
          exact (hw h.1.symm).elim

/-- The closed bridge above any seed point prevents first countability. -/
theorem not_firstCountableTopology [TopologicalSpace B] [T1Space B] [Nonempty B] :
    ¬ FirstCountableTopology (BiconnectedBridgeTree B) := fun _ ↦
  BiconnectedBridge.not_firstCountableTopology
    (isClosedEmbedding_copy_base (Classical.ofNonempty : B)).isEmbedding.firstCountableTopology

/-- The tree over a nonempty T₁ seed is nonmetrizable. -/
theorem not_metrizableSpace [TopologicalSpace B] [T1Space B] [Nonempty B] :
    ¬ MetrizableSpace (BiconnectedBridgeTree B) := fun _ ↦
  not_firstCountableTopology (B := B) inferInstance

end TopologyByExample.BiconnectedBridgeTree
