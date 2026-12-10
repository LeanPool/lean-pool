/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Sigma-locally finite bases

Local finiteness is measured in the ambient space. No separation assumption is included.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set TopologicalSpace Topology

namespace TopologyByExample

/-- A topological basis that is a countable union of locally finite families. -/
class SigmaLocallyFiniteBase (X : Type*) [TopologicalSpace X] : Prop where
  /-- The basis and its locally finite layers. -/
  exists_basis : ∃ B : ℕ → Set (Set X), IsTopologicalBasis (⋃ n, B n) ∧
    ∀ n, LocallyFinite (fun b : B n ↦ (b : Set X))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A countable basis is a countable union of singleton families. -/
instance (priority := 100) sigmaLocallyFiniteBase_of_secondCountableTopology
    [SecondCountableTopology X] : SigmaLocallyFiniteBase X := by
  obtain ⟨b, hb⟩ := exists_seq_basis X
  refine ⟨⟨fun n ↦ {b n}, ?_, fun n ↦ locallyFinite_of_finite _⟩⟩
  simpa only [iUnion_singleton_eq_range] using hb

/-- An inducing map pulls back a sigma-locally finite basis. -/
theorem sigmaLocallyFiniteBase_of_isInducing {f : X → Y} (hf : IsInducing f)
    [SigmaLocallyFiniteBase Y] : SigmaLocallyFiniteBase X := by
  obtain ⟨B, hB, hBf⟩ := SigmaLocallyFiniteBase.exists_basis (X := Y)
  refine ⟨⟨fun n ↦ (Set.preimage f) '' B n, ?_, ?_⟩⟩
  · simpa only [image_iUnion] using hf.isTopologicalBasis hB
  · intro n
    have he : (Set.preimage f) '' B n = range (fun b : B n ↦ f ⁻¹' (b : Set Y)) := by
      ext s
      simp
    change LocallyFinite (fun b : (Set.preimage f) '' B n ↦ (b : Set X))
    rw [he]
    exact ((hBf n).preimage_continuous hf.continuous).on_range

/-- Sigma-locally finite bases are inherited by subspaces. -/
instance (priority := 100) sigmaLocallyFiniteBase_subtype [SigmaLocallyFiniteBase X]
    (s : Set X) : SigmaLocallyFiniteBase s :=
  sigmaLocallyFiniteBase_of_isInducing IsInducing.subtypeVal

/-- Having a sigma-locally finite basis is invariant under homeomorphisms. -/
theorem Homeomorph.sigmaLocallyFiniteBase_iff (e : X ≃ₜ Y) :
    SigmaLocallyFiniteBase X ↔ SigmaLocallyFiniteBase Y := by
  constructor
  · intro h
    exact sigmaLocallyFiniteBase_of_isInducing e.symm.isInducing
  · intro h
    exact sigmaLocallyFiniteBase_of_isInducing e.isInducing

/-- At each point a sigma-locally finite basis has only countably many members. -/
instance (priority := 100) firstCountableTopology_of_sigmaLocallyFiniteBase
    [SigmaLocallyFiniteBase X] : FirstCountableTopology X := by
  obtain ⟨B, hB, hBf⟩ := SigmaLocallyFiniteBase.exists_basis (X := X)
  refine ⟨fun x ↦ Filter.HasCountableBasis.isCountablyGenerated ⟨hB.nhds_hasBasis, ?_⟩⟩
  have hn : ∀ n, {b ∈ B n | x ∈ b}.Countable := by
    intro n
    have he : Subtype.val '' {b : B n | x ∈ (b : Set X)} = {b ∈ B n | x ∈ b} := by
      ext b
      simp [and_comm]
    rw [← he]
    exact ((hBf n).point_finite x).countable.image _
  apply (countable_iUnion hn).mono
  rintro b ⟨hb, hx⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 hb
  exact mem_iUnion.2 ⟨n, hn, hx⟩

/-- The singleton basis of a discrete space is locally finite. -/
instance (priority := 100) sigmaLocallyFiniteBase_of_discreteTopology [DiscreteTopology X] :
    SigmaLocallyFiniteBase X := by
  have hlf : LocallyFinite (fun x : X ↦ ({x} : Set X)) := by
    intro x
    refine ⟨{x}, (isOpen_discrete _).mem_nhds (mem_singleton x), ?_⟩
    apply (finite_singleton x).subset
    intro y hy
    obtain ⟨z, hz, hzx⟩ := hy
    simpa only [mem_singleton_iff] using hz.symm.trans hzx
  refine ⟨⟨fun _ ↦ range (fun x : X ↦ ({x} : Set X)), ?_, fun _ ↦ hlf.on_range⟩⟩
  rw [iUnion_const]
  convert isTopologicalBasis_singletons X using 1
  ext s
  simp [eq_comm]

end TopologyByExample
