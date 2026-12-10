/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteOpenPartition

/-!
# Grouping a discrete compact-open family

Grouping the members of a discrete family preserves discreteness. Finite groups
of compact clopen sets remain compact and clopen. The Nyikos extension groups the
pieces at heights at most the designated height of a new point.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {κ : ι → Type*}

/-- The unions within separate groups of a discrete family form a discrete family. -/
theorem IsDiscreteFamily.sigma_iUnion {F : (Σ i, κ i) → Set X} (hF : IsDiscreteFamily F) :
    IsDiscreteFamily (fun i ↦ ⋃ j, F ⟨i, j⟩) := by
  intro x
  obtain ⟨U, hUo, hxU, hU⟩ := hF x
  refine ⟨U, hUo, hxU, ?_⟩
  rintro i k ⟨y, hyU, hy⟩ ⟨z, hzU, hz⟩
  obtain ⟨j, hyj⟩ := mem_iUnion.1 hy
  obtain ⟨l, hzl⟩ := mem_iUnion.1 hz
  exact congrArg Sigma.fst (hU ⟨i, j⟩ ⟨k, l⟩ ⟨y, hyU, hyj⟩ ⟨z, hzU, hzl⟩)

/-- Finite groups of compact members remain compact. -/
theorem isCompact_finite_group [∀ i, Finite (κ i)] {F : (Σ i, κ i) → Set X}
    (hF : ∀ s, IsCompact (F s)) (i : ι) : IsCompact (⋃ j, F ⟨i, j⟩) :=
  isCompact_iUnion (fun j ↦ hF ⟨i, j⟩)

/-- Finite groups of clopen members remain clopen. -/
theorem isClopen_finite_group [∀ i, Finite (κ i)] {F : (Σ i, κ i) → Set X}
    (hF : ∀ s, IsClopen (F s)) (i : ι) : IsClopen (⋃ j, F ⟨i, j⟩) :=
  ⟨isClosed_iUnion_of_finite (fun j ↦ (hF ⟨i, j⟩).isClosed),
    isOpen_iUnion (fun j ↦ (hF ⟨i, j⟩).isOpen)⟩

end TopologyByExample
