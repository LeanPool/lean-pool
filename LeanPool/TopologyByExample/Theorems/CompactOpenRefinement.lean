/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DiscreteOpenPartition
public import LeanPool.TopologyByExample.Theorems.DiscreteOpenRefinements
public import Mathlib.Topology.InductiveDimension.Classes

/-!
# Discrete compact-open neighbourhood refinements

In a zero-dimensional locally compact space, each neighbourhood contains a
compact clopen neighbourhood. Collectionwise normality permits these choices
simultaneously around a discrete family of points while retaining discreteness.
The prescribed open sets can encode finitely many avoidance conditions at each
point of a ladder.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

variable {X : Type*} [TopologicalSpace X]

/-- Every neighbourhood in a zero-dimensional locally compact space contains
    a compact clopen neighbourhood. -/
theorem exists_compact_isClopen_mem_nhds [ZeroDimensionalSpace X]
    [WeaklyLocallyCompactSpace X] {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ K, IsCompact K ∧ IsClopen K ∧ x ∈ K ∧ K ⊆ U := by
  obtain ⟨C, hCc, hCx⟩ := exists_compact_mem_nhds x
  obtain ⟨K, hK, hKU⟩ := (nhds_basis_isClopen x).mem_iff.1 (inter_mem hCx hU)
  exact ⟨K, hCc.of_isClosed_subset hK.1.isClosed (hKU.trans inter_subset_left),
    hK.1, hK.2, hKU.trans inter_subset_right⟩

/-- Compact clopen neighbourhoods form a neighbourhood basis. -/
theorem nhds_basis_compact_isClopen [ZeroDimensionalSpace X]
    [WeaklyLocallyCompactSpace X] (x : X) :
    (𝓝 x).HasBasis (fun K : Set X ↦ IsCompact K ∧ IsClopen K ∧ x ∈ K) id := by
  rw [hasBasis_iff]
  intro U
  constructor
  · intro hU
    obtain ⟨K, hKc, hKo, hxK, hKU⟩ := exists_compact_isClopen_mem_nhds hU
    exact ⟨K, ⟨hKc, hKo, hxK⟩, hKU⟩
  · rintro ⟨K, ⟨_, hKo, hxK⟩, hKU⟩
    exact mem_of_superset (hKo.isOpen.mem_nhds hxK) hKU

/-- Discrete points admit a discrete compact clopen expansion inside prescribed open sets. -/
theorem discrete_compact_isClopen_expansion [CollectionwiseNormalSpace X]
    [T1Space X] [ZeroDimensionalSpace X] [WeaklyLocallyCompactSpace X]
    {ι : Type*} (p : ι → X) (hp : IsDiscreteFamily (fun i ↦ {p i}))
    (O : ι → Set X) (hOo : ∀ i, IsOpen (O i)) (hpO : ∀ i, p i ∈ O i) :
    ∃ K : ι → Set X, (∀ i, IsCompact (K i)) ∧ (∀ i, IsClopen (K i)) ∧
      (∀ i, p i ∈ K i) ∧ (∀ i, K i ⊆ O i) ∧ IsDiscreteFamily K := by
  obtain ⟨W, hWo, hpW, hWO, hW⟩ := CollectionwiseNormalSpace.discrete_open_expansion
    (fun i ↦ {p i}) O (fun _ ↦ isClosed_singleton) hp hOo
    (fun i ↦ singleton_subset_iff.2 (hpO i))
  choose K hKc hKo hpK hKW using fun i ↦
    exists_compact_isClopen_mem_nhds ((hWo i).mem_nhds (hpW i rfl))
  exact ⟨K, hKc, hKo, hpK, fun i ↦ (hKW i).trans (hWO i), hW.mono hKW⟩

end TopologyByExample
