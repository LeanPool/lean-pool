/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteCompactExtensionTopology

/-!
# Discrete tail families in a compact-open extension

The compactified sequences are a discrete family of open-and-closed components.
Consequently, arbitrary unions of selected tails are clopen. These unions define
the additional separation sets at a successor block of the Nyikos construction.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped OnePoint

namespace TopologyByExample.DiscreteCompactExtension.Data

variable {X : Type*} [TopologicalSpace X] {ι : Type*}
variable (D : Data (X := X) (ι := ι))

/-- Different compactified components are disjoint. -/
theorem component_index_unique {i j : ι} {z : D.Model}
    (hi : z ∈ range (D.component i)) (hj : z ∈ range (D.component j)) : i = j := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, he⟩ := hj
  exact (congrArg Sigma.fst (Sum.inr.inj he)).symm

/-- The compactified components form a discrete family throughout the extension. -/
theorem discrete_components : IsDiscreteFamily (fun j ↦ range (D.component j)) := by
  rintro (x | ⟨j, x⟩)
  · refine ⟨range Sum.inl, isOpen_range_inl, mem_range_self x, ?_⟩
    rintro i j ⟨y, ⟨a, rfl⟩, ⟨b, he⟩⟩ _
    simp [component] at he
  · refine ⟨range (D.component j), (D.isOpenEmbedding_component j).isOpen_range,
      mem_range_self x, ?_⟩
    rintro i k ⟨y, hyj, hyi⟩ ⟨z, hzj, hzk⟩
    exact (D.component_index_unique hyj hyi).symm.trans (D.component_index_unique hzj hzk)

/-- Choosing one tail in each sequence still gives a discrete family. -/
theorem discrete_tails (cut : ι → ℕ) : IsDiscreteFamily (fun j ↦ D.tail j (cut j)) :=
  D.discrete_components.mono fun _ ↦ image_subset_range _ _

/-- An arbitrary union of selected sequence tails is clopen. -/
theorem isClopen_biUnion_tails (cut : ι → ℕ) (S : Set ι) :
    IsClopen (⋃ j ∈ S, D.tail j (cut j)) :=
  ⟨(D.discrete_tails cut).isClosed_biUnion (fun j ↦ D.isClosed_tail j (cut j)) S,
    isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ D.isOpen_tail j (cut j)⟩

/-- A tail consists of its new point and the old points in sufficiently late pieces. -/
theorem mem_tail_iff (j : ι) (m : ℕ) (z : D.Model) :
    z ∈ D.tail j m ↔ z = D.added j ∨
      ∃ n, m ≤ n ∧ ∃ x : D.piece (j, n), z = D.old x.val := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    induction y using OnePoint.rec with
    | infty => exact Or.inl rfl
    | coe y =>
      exact Or.inr ⟨y.1, (CompactSequence.coe_mem_tail _ m y).1 hy,
        y.2, (D.old_of_piece j y.1 y.2).symm⟩
  · rintro (rfl | ⟨n, hn, x, rfl⟩)
    · exact D.added_mem_tail j m
    · rw [D.old_of_piece]
      exact mem_image_of_mem _
        ((CompactSequence.coe_mem_tail (fun n ↦ D.piece (j, n)) m ⟨n, x⟩).2 hn)

/-- The old trace of a tail is exactly the union of the corresponding old pieces. -/
theorem old_mem_tail_iff (j : ι) (m : ℕ) (x : X) :
    D.old x ∈ D.tail j m ↔ ∃ n, m ≤ n ∧ x ∈ D.piece (j, n) := by
  rw [D.mem_tail_iff]
  constructor
  · rintro (h | ⟨n, hn, y, he⟩)
    · exact (D.old_ne_added x j h).elim
    · exact ⟨n, hn, D.isOpenEmbedding_old.injective he ▸ y.property⟩
  · rintro ⟨n, hn, hx⟩
    exact Or.inr ⟨n, hn, ⟨x, hx⟩, rfl⟩

end TopologyByExample.DiscreteCompactExtension.Data
