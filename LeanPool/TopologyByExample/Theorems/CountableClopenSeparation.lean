/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.SigmaCompactZeroDimensional
public import LeanPool.TopologyByExample.Theorems.Compactness
public import LeanPool.TopologyByExample.Theorems.CollectionwiseNormal
public import Mathlib.Topology.Compactness.Paracompact

/-!
# Clopen separation in countable locally compact spaces

A countable locally compact zero-dimensional Hausdorff space separates a closed
set from a disjoint closed set by a clopen set. The same argument inside an open
subspace gives a relatively clopen separator. These are applications of the
sigma-compact separation theorem, with normality obtained from paracompactness.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

/-- Countable locally compact Hausdorff spaces are collectionwise normal. -/
theorem collectionwiseNormalSpace_of_countable_locallyCompact {X : Type*}
    [TopologicalSpace X] [Countable X] [T2Space X] [WeaklyLocallyCompactSpace X] :
    CollectionwiseNormalSpace X := by
  let := sigmaCompactSpace_of_countable (X := X)
  exact collectionwiseNormalSpace_of_paracompactSpace

/-- A closed subset of an open set in a countable locally compact zero-dimensional
    Hausdorff space is contained in a clopen subset of that open set. -/
theorem exists_clopen_separator_of_countable_locallyCompact {X : Type*}
    [TopologicalSpace X] [Countable X] [T2Space X] [WeaklyLocallyCompactSpace X]
    [ZeroDimensionalSpace X] {A U : Set X} (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) : ∃ Z, IsClopen Z ∧ A ⊆ Z ∧ Z ⊆ U := by
  let := sigmaCompactSpace_of_countable (X := X)
  let := collectionwiseNormalSpace_of_countable_locallyCompact (X := X)
  obtain ⟨K, hK, hcover⟩ := SigmaCompactSpace.exists_compact_covering (X := X)
  obtain ⟨Z, hZ, hAZ, hZU⟩ :=
    SigmaCompactSeparation.exists_isClopen_separator_of_compact_cover K hK hcover
      hA hU.isClosed_compl (disjoint_left.2 (fun x hx hn ↦ hn (hAU hx)))
  exact ⟨Z, hZ, hAZ, fun x hx ↦ by by_contra hn; exact disjoint_left.1 hZU hx hn⟩

/-- The relative version gives an open separator whose complement is open within
    the specified open subspace. -/
theorem exists_relatively_clopen_separator_of_countable_locallyCompact {X : Type*}
    [TopologicalSpace X] [Countable X] [T2Space X] [WeaklyLocallyCompactSpace X]
    [ZeroDimensionalSpace X] {A H U : Set X} (hH : IsOpen H) (hU : IsOpen U)
    (hA : IsClosed ((Subtype.val : H → X) ⁻¹' A)) (hAH : A ⊆ H) (hAU : A ⊆ U) :
    ∃ W, IsOpen W ∧ A ⊆ W ∧ W ⊆ H ∩ U ∧ IsOpen (H \ W) := by
  let : LocallyCompactSpace H := hH.isOpenEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨Z, hZ, hAZ, hZU⟩ := exists_clopen_separator_of_countable_locallyCompact
    hA (hU.preimage continuous_subtype_val) (fun x hx ↦ hAU hx)
  refine ⟨Subtype.val '' Z, hH.isOpenEmbedding_subtypeVal.isOpenMap Z hZ.isOpen, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨⟨x, hAH hx⟩, hAZ hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.property, hZU hx⟩
  · have he : H \ (Subtype.val '' Z) = Subtype.val '' Zᶜ := by
      ext x
      constructor
      · rintro ⟨hxH, hxZ⟩
        exact ⟨⟨x, hxH⟩, fun hz ↦ hxZ ⟨⟨x, hxH⟩, hz, rfl⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, fun h ↦ hx (Subtype.val_injective.mem_set_image.1 h)⟩
    rw [he]
    exact hH.isOpenEmbedding_subtypeVal.isOpenMap Zᶜ hZ.compl.isOpen

end TopologyByExample
