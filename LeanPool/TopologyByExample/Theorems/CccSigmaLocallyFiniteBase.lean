/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CountableChainCondition
public import LeanPool.TopologyByExample.Theorems.Paracompactness
public import LeanPool.TopologyByExample.Theorems.SigmaLocallyFiniteBase

/-!
# Countability of sigma-locally finite bases

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X] [SigmaLocallyFiniteBase X]

private theorem secondCountableTopology_of_countable_layers
    (h : ∀ S : Set (Set X), LocallyFinite (fun s : S ↦ (s : Set X)) →
      (∀ s : S, IsOpen (s : Set X)) → {s : S | (s : Set X).Nonempty}.Countable) :
    SecondCountableTopology X := by
  obtain ⟨B, hB, hlf⟩ := SigmaLocallyFiniteBase.exists_basis (X := X)
  have hc (n : ℕ) : (Subtype.val '' {b : B n | (b : Set X).Nonempty}).Countable :=
    (h (B n) (hlf n) (fun b ↦ hB.isOpen (mem_iUnion.2 ⟨n, b.property⟩))).image _
  apply hB.sdiff_empty.secondCountableTopology
  apply (countable_iUnion hc).mono
  rintro s ⟨hs, hne⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hs
  exact mem_iUnion.2 ⟨n, ⟨⟨s, hn⟩, (nonempty_iff_ne_empty.symm).1 hne, rfl⟩⟩

/-- The countable chain condition makes a sigma-locally finite base countable. -/
theorem secondCountableTopology_of_sigmaLocallyFiniteBase_of_ccc
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : SecondCountableTopology X :=
  secondCountableTopology_of_countable_layers fun _ hlf hopen ↦
    hlf.countable_nonempty_of_ccc hccc hopen

/-- A countably compact space with a sigma-locally finite base is second countable. -/
theorem secondCountableTopology_of_sigmaLocallyFiniteBase_of_countablyCompactSpace
    [CountablyCompactSpace X] : SecondCountableTopology X :=
  secondCountableTopology_of_countable_layers fun _ hlf _ ↦
    hlf.finite_nonempty_of_countablyCompactSpace.countable

/-- A separable space with a sigma-locally finite base is second countable. -/
theorem secondCountableTopology_of_sigmaLocallyFiniteBase_of_separableSpace
    [SeparableSpace X] : SecondCountableTopology X :=
  secondCountableTopology_of_sigmaLocallyFiniteBase_of_ccc countableChainCondition_of_separableSpace

end TopologyByExample
