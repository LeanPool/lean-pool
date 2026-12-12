/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtension

/-!
# Closed-set preservation in a compact-open extension

A closed subset of the old space remains closed after adjoining the new limit
points if, in every sequence of pieces, it misses a tail. This is the finite
avoidance condition used to preserve earlier separations in the Nyikos recursion.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace TopologyByExample.DiscreteCompactExtension.Data

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable (D : Data (X := X) (ι := ι))

/-- Old-point membership is unchanged by the embedding. -/
theorem old_mem_image (F : Set X) (x : X) : D.old x ∈ D.old '' F ↔ x ∈ F :=
  D.isOpenEmbedding_old.injective.mem_set_image

/-- An image of old points contains no new point. -/
theorem added_notMem_image (F : Set X) (j : ι) : D.added j ∉ D.old '' F := by
  rintro ⟨x, _, h⟩
  exact D.old_ne_added x j h

/-- The trace of an old subset on a compactified sequence. -/
theorem component_preimage_old_image (F : Set X) (j : ι) :
    D.component j ⁻¹' (D.old '' F) =
      OnePoint.some '' {x : Σ n, D.piece (j, n) | x.2.val ∈ F} := by
  ext z
  induction z using OnePoint.rec with
  | infty =>
    change D.added j ∈ D.old '' F ↔ _
    exact iff_of_false (D.added_notMem_image F j) OnePoint.infty_notMem_image_coe
  | coe z =>
    change D.component j (OnePoint.some z) ∈ D.old '' F ↔ _
    rw [show D.component j (OnePoint.some z) = D.old z.2.val from
      (D.old_of_piece j z.1 z.2).symm]
    rw [D.old_mem_image]
    exact (OnePoint.coe_injective.mem_set_image
      (s := {x : Σ n, D.piece (j, n) | x.2.val ∈ F}) (a := z)).symm

/-- The trace of an old subset on the untouched complement. -/
theorem inl_preimage_old_image (F : Set X) :
    Sum.inl ⁻¹' (D.old '' F) = {x : D.remainder | x.val ∈ F} := by
  ext x
  change Sum.inl x ∈ D.old '' F ↔ x.val ∈ F
  rw [← D.old_of_remainder x, D.old_mem_image]

/-- A closed set missing a tail of every new sequence remains closed. -/
theorem isClosed_image_old_of_eventually_disjoint {F : Set X} (hF : IsClosed F)
    (havoid : ∀ j, ∃ m, ∀ n, m ≤ n → Disjoint F (D.piece (j, n))) :
    IsClosed (D.old '' F) := by
  rw [isClosed_sum_iff]
  constructor
  · rw [D.inl_preimage_old_image]
    exact hF.preimage continuous_subtype_val
  · rw [isClosed_sigma_iff]
    intro j
    change IsClosed (D.component j ⁻¹' (D.old '' F))
    rw [D.component_preimage_old_image, OnePoint.isClosed_image_coe]
    have hc : IsClosed {x : Σ n, D.piece (j, n) | x.2.val ∈ F} :=
      hF.preimage (continuous_sigma fun _ ↦ continuous_subtype_val)
    refine ⟨hc, ?_⟩
    obtain ⟨m, hm⟩ := havoid j
    apply (CompactSequence.isCompact_head (fun n ↦ D.piece (j, n)) m).of_isClosed_subset hc
    intro x hx
    change x.1 < m
    by_contra hn
    exact disjoint_left.1 (hm x.1 (Nat.le_of_not_gt hn)) hx x.2.property

/-- A clopen old set missing every new sequence eventually remains clopen. -/
theorem isClopen_image_old_of_eventually_disjoint {F : Set X} (hF : IsClopen F)
    (havoid : ∀ j, ∃ m, ∀ n, m ≤ n → Disjoint F (D.piece (j, n))) :
    IsClopen (D.old '' F) :=
  ⟨D.isClosed_image_old_of_eventually_disjoint hF.isClosed havoid,
    D.isOpenEmbedding_old.isOpenMap _ hF.isOpen⟩

end TopologyByExample.DiscreteCompactExtension.Data
