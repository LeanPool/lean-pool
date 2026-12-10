/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ClopenDispersionTreeTopology

/-!
# The closed collapse ports of the dispersion tree

The upper ports in the different copies remain disjoint from the gluing
core. Their union is closed and meets every nonempty clopen of the tree.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Metric

namespace TopologyByExample.ClopenDispersionTree

open MetricAmalgam

/-- An upper port in the normalized seed. -/
def seedUpper (n : ℕ) : Seed := ClopenTransversalSeed.normalizedHomeomorph.symm
  (ClopenTransversalSeed.upperPort n)

/-- Upper ports are distinct from the root and all child ports. -/
theorem seedUpper_ne_seedPort (n : ℕ) (k : Option ℕ) : seedUpper n ≠ seedPort k := by
  intro h
  have he := congrArg ClopenTransversalSeed.normalizedHomeomorph h
  cases k with
  | none =>
    exact ClopenTransversalSeed.sectionMap_notMem_upperPorts _ ⟨n, he⟩
  | some m =>
    apply ClopenTransversalSeed.upperPort_notMem_thin n
    have hh : ClopenTransversalSeed.upperPort n = ClopenTransversalSeed.childPort m := he
    rw [hh]
    exact ClopenTransversalSeed.data.boundary_port_mem_thin m

/-- Upper ports do not belong to the common gluing core. -/
theorem ofSeed_upper_notMem_core (s : Node) (n : ℕ) :
    ofSeed s (seedUpper n) ∉ range (core port isometry_port) := by
  rintro ⟨k, hk⟩
  rw [core_eq_ofPiece port isometry_port s] at hk
  have he := (isometry_ofPiece port isometry_port s).injective hk
  by_cases hmem : k.val ∈ labels s
  · rw [show k = DiscreteCore.mk k.val from rfl, port,
      Padding.port_mem (labels s) (localPort s) k.val hmem] at he
    have hh : localPort s ⟨k.val, hmem⟩ = seedUpper n := by
      exact Sum.inl.inj (congrArg BoundedMetric.val he)
    exact seedUpper_ne_seedPort n _ hh.symm
  · rw [show k = DiscreteCore.mk k.val from rfl, port,
      Padding.port_notMem (labels s) (localPort s) k.val hmem] at he
    have hh := congrArg (fun x : Piece s ↦ x.val) he
    cases hh

/-- The closed set of all ports designated for collapse. -/
def collapseSet : Set Tree := ⋃ s, ofSeed s '' range seedUpper

/-- In one seed, the collapse set consists exactly of that seed's upper ports. -/
theorem ofSeed_mem_collapseSet (s : Node) (x : Seed) :
    ofSeed s x ∈ collapseSet ↔ x ∈ range seedUpper := by
  constructor
  · intro hx
    obtain ⟨t, y, ⟨n, rfl⟩, hxy⟩ := mem_iUnion.mp hx
    by_cases hst : t = s
    · subst t
      exact ⟨n, (isometry_ofSeed s).injective hxy⟩
    · exact False.elim (ofSeed_upper_notMem_core t n
        (ofPiece_eq_of_ne_mem_core port isometry_port hst hxy))
  · intro hx
    exact mem_iUnion.mpr ⟨s, x, hx, rfl⟩

/-- The collapse ports are closed within one normalized seed. -/
theorem isClosed_seedUpper : IsClosed (range seedUpper) := by
  have he : range seedUpper = ClopenTransversalSeed.normalizedHomeomorph ⁻¹'
      range ClopenTransversalSeed.upperPort := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp [seedUpper]⟩
    · rintro ⟨n, hn⟩
      exact ⟨n, by simpa [seedUpper] using
        (congrArg ClopenTransversalSeed.normalizedHomeomorph.symm hn)⟩
  rw [he]
  exact ClopenTransversalSeed.isClosed_upperPorts.preimage
    ClopenTransversalSeed.normalizedHomeomorph.continuous

/-- The entire set of collapse ports is closed. -/
theorem isClosed_collapseSet : IsClosed collapseSet :=
  (locallyFinite_ofSeed.subset (fun _ ↦ image_subset_range _ _)).isClosed_iUnion
    (fun s ↦ (isometry_ofSeed s).isClosedEmbedding.isClosedMap _ isClosed_seedUpper)

/-- The collapse set is nonempty. -/
theorem collapseSet_nonempty : collapseSet.Nonempty :=
  ⟨ofSeed [] (seedUpper 0), (ofSeed_mem_collapseSet _ _).mpr (mem_range_self 0)⟩

/-- No gluing node is collapsed. -/
theorem node_notMem_collapseSet (s : Node) : node s ∉ collapseSet := by
  rw [node_eq_ofSeed_root, ofSeed_mem_collapseSet]
  rintro ⟨n, hn⟩
  exact seedUpper_ne_seedPort n none hn

/-- Every nonempty clopen subset meets the collapse set. -/
theorem clopen_meets_collapseSet {U : Set Tree} (hU : IsClopen U) (hne : U.Nonempty) :
    (U ∩ collapseSet).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨s, a, rfl⟩ := exists_ofSeed x
  let e := ClopenTransversalSeed.normalizedHomeomorph
  have hC := hU.preimage ((isometry_ofSeed s).continuous.comp e.symm.continuous)
  have hn : ((ofSeed s ∘ e.symm) ⁻¹' U).Nonempty := ⟨e a, by simpa using hx⟩
  obtain ⟨n, hn⟩ := ClopenTransversalSeed.clopen_meets_upperPorts hC hn
  exact ⟨ofSeed s (seedUpper n), hn, (ofSeed_mem_collapseSet _ _).mpr (mem_range_self n)⟩

/-- The tree with all collapse ports deleted. -/
abbrev PuncturedTree := ↥(collapseSetᶜ)

instance : PolishSpace PuncturedTree := isClosed_collapseSet.isOpen_compl.polishSpace

/-- A punctured seed embeds in the punctured tree. -/
def puncturedOfSeed (s : Node) (x : ClopenTransversalSeed.Punctured) : PuncturedTree :=
  ⟨ofSeed s (ClopenTransversalSeed.normalizedHomeomorph.symm x.val), by
    change ofSeed s (ClopenTransversalSeed.normalizedHomeomorph.symm x.val) ∉ collapseSet
    rw [ofSeed_mem_collapseSet]
    rintro ⟨n, hn⟩
    exact x.property ⟨n, by simpa [seedUpper] using
      (congrArg ClopenTransversalSeed.normalizedHomeomorph hn)⟩⟩

/-- The punctured seed inclusions are continuous. -/
theorem continuous_puncturedOfSeed (s : Node) : Continuous (puncturedOfSeed s) :=
  (((isometry_ofSeed s).continuous.comp
    ClopenTransversalSeed.normalizedHomeomorph.symm.continuous).comp
      continuous_subtype_val).subtype_mk _

/-- Every punctured-tree point lies in a punctured seed. -/
theorem exists_puncturedOfSeed (x : PuncturedTree) :
    ∃ s y, puncturedOfSeed s y = x := by
  obtain ⟨s, a, ha⟩ := exists_ofSeed x.val
  have hn : ClopenTransversalSeed.normalizedHomeomorph a ∉
      range ClopenTransversalSeed.upperPort := by
    rintro ⟨n, hn⟩
    apply x.property
    rw [← ha, ofSeed_mem_collapseSet]
    exact ⟨n, by simpa [seedUpper] using
      (congrArg ClopenTransversalSeed.normalizedHomeomorph.symm hn)⟩
  refine ⟨s, ⟨ClopenTransversalSeed.normalizedHomeomorph a, hn⟩, Subtype.ext ?_⟩
  simpa [puncturedOfSeed] using ha

/-- Each punctured seed retains its original topology in the punctured tree. -/
theorem isEmbedding_puncturedOfSeed (s : Node) : IsEmbedding (puncturedOfSeed s) := by
  apply IsEmbedding.of_comp (f := puncturedOfSeed s) (g := Subtype.val)
  · exact continuous_puncturedOfSeed s
  · exact continuous_subtype_val
  · exact ((isometry_ofSeed s).isEmbedding.comp
      ClopenTransversalSeed.normalizedHomeomorph.symm.isEmbedding).comp IsEmbedding.subtypeVal

/-- The punctured seed image is the trace of the corresponding closed seed image. -/
theorem range_puncturedOfSeed (s : Node) : range (puncturedOfSeed s) =
    (Subtype.val : PuncturedTree → Tree) ⁻¹' range (ofSeed s) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_range_self _
  · rintro ⟨a, ha⟩
    have hn : ClopenTransversalSeed.normalizedHomeomorph a ∉
        range ClopenTransversalSeed.upperPort := by
      rintro ⟨n, hn⟩
      apply x.property
      rw [← ha, ofSeed_mem_collapseSet]
      exact ⟨n, by simpa [seedUpper] using
        (congrArg ClopenTransversalSeed.normalizedHomeomorph.symm hn)⟩
    refine ⟨⟨ClopenTransversalSeed.normalizedHomeomorph a, hn⟩, Subtype.ext ?_⟩
    simpa [puncturedOfSeed] using ha

/-- Punctured seed copies are closed in the punctured tree. -/
theorem isClosed_range_puncturedOfSeed (s : Node) : IsClosed (range (puncturedOfSeed s)) := by
  rw [range_puncturedOfSeed]
  exact (isClosed_range_ofSeed s).preimage continuous_subtype_val

/-- Punctured seed copies cover the punctured tree. -/
theorem iUnion_range_puncturedOfSeed : ⋃ s, range (puncturedOfSeed s) =
    (univ : Set PuncturedTree) := by
  ext x
  simp only [mem_iUnion, mem_range, mem_univ, iff_true]
  exact exists_puncturedOfSeed x

/-- The punctured seed cover is locally finite. -/
theorem locallyFinite_puncturedOfSeed : LocallyFinite (fun s ↦ range (puncturedOfSeed s)) := by
  simp only [range_puncturedOfSeed]
  exact locallyFinite_ofSeed.preimage_continuous continuous_subtype_val

end TopologyByExample.ClopenDispersionTree
