/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.CompactOpenRefinement

/-!
# Unions of coherent open stages

An increasing linearly ordered family of spaces, with open embedding inclusions,
has a topology on its union that restricts to the given topology on every stage.
Each stage remains open. This is the limit-stage construction for the Nyikos space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample.CoherentOpenUnion

variable {X ι : Type*} [LinearOrder ι]

/-- Increasing coherent topologies on subsets that cover the eventual carrier. -/
structure Data (X ι : Type*) [LinearOrder ι] where
  /-- The carrier of each stage. -/
  stage : ι → Set X
  /-- Earlier carriers are included in later carriers. -/
  monotone : Monotone stage
  /-- Every eventual point appears at some stage. -/
  cover : ⋃ i, stage i = univ
  /-- The topology specified before forming the union. -/
  topology : ∀ i, TopologicalSpace (stage i)
  /-- The given topologies agree on earlier stages, which remain open. -/
  openEmbedding : ∀ i j (h : i ≤ j),
    @IsOpenEmbedding (stage i) (stage j) (topology i) (topology j)
      (fun x ↦ ⟨x.val, monotone h x.property⟩)

namespace Data

variable (D : Data X ι)

/-- A stage carrying its specified topology. -/
def Stage (i : ι) := D.stage i

instance (i : ι) : TopologicalSpace (D.Stage i) := D.topology i

/-- The coherent inclusion from an earlier stage to a later one. -/
def transition {i j : ι} (h : i ≤ j) : D.Stage i → D.Stage j :=
  fun x ↦ ⟨x.val, D.monotone h x.property⟩

/-- Every stage inclusion is an open embedding by coherence. -/
theorem isOpenEmbedding_transition {i j : ι} (h : i ≤ j) :
    IsOpenEmbedding (D.transition h) := D.openEmbedding i j h

/-- The union carrier, with its topology supplied by all the stages. -/
def Space (_D : Data X ι) := X

/-- The inclusion of a stage into the union carrier. -/
def inclusion (i : ι) : D.Stage i → D.Space := Subtype.val

instance : TopologicalSpace D.Space :=
  ⨆ i, TopologicalSpace.coinduced (D.inclusion i) inferInstance

/-- A set in the union is open precisely when all its traces are open. -/
theorem isOpen_iff (U : Set D.Space) :
    IsOpen U ↔ ∀ i, IsOpen (D.inclusion i ⁻¹' U) := by
  rw [isOpen_iSup_iff]
  rfl

/-- The stage inclusions are continuous. -/
theorem continuous_inclusion (i : ι) : Continuous (D.inclusion i) := by
  constructor
  intro U hU
  exact (D.isOpen_iff U).1 hU i

/-- The trace of an earlier-stage image on a later stage. -/
theorem preimage_inclusion_image_of_le {i j : ι} (h : i ≤ j) (U : Set (D.Stage i)) :
    D.inclusion j ⁻¹' (D.inclusion i '' U) = D.transition h '' U := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, Subtype.ext he⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩

/-- The trace of a later-stage image on an earlier stage. -/
theorem preimage_inclusion_image_of_ge {i j : ι} (h : j ≤ i) (U : Set (D.Stage i)) :
    D.inclusion j ⁻¹' (D.inclusion i '' U) = D.transition h ⁻¹' U := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have : y = D.transition h x := Subtype.ext he
    change D.transition h x ∈ U
    exact this ▸ hy
  · intro hx
    exact ⟨D.transition h x, hx, rfl⟩

/-- The stage inclusions send open sets to open sets of the union. -/
theorem isOpenMap_inclusion (i : ι) : IsOpenMap (D.inclusion i) := by
  intro U hU
  rw [D.isOpen_iff]
  intro j
  rcases le_total i j with h | h
  · rw [D.preimage_inclusion_image_of_le h]
    exact (D.isOpenEmbedding_transition h).isOpenMap U hU
  · rw [D.preimage_inclusion_image_of_ge h]
    exact hU.preimage (D.isOpenEmbedding_transition h).continuous

/-- Every stage is an open subspace with exactly its specified topology. -/
theorem isOpenEmbedding_inclusion (i : ι) : IsOpenEmbedding (D.inclusion i) :=
  .of_continuous_injective_isOpenMap (D.continuous_inclusion i) Subtype.val_injective
    (D.isOpenMap_inclusion i)

/-- Every point of the union belongs to a stage. -/
theorem exists_stage (x : D.Space) : ∃ i, ∃ y : D.Stage i, D.inclusion i y = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (D.cover.symm ▸ mem_univ x)
  exact ⟨i, ⟨x, hi⟩, rfl⟩

/-- Two points always belong to a common stage. -/
theorem exists_common_stage (x y : D.Space) :
    ∃ i, ∃ a b : D.Stage i, D.inclusion i a = x ∧ D.inclusion i b = y := by
  obtain ⟨i, a, rfl⟩ := D.exists_stage x
  obtain ⟨j, b, rfl⟩ := D.exists_stage y
  exact ⟨max i j, D.transition (le_max_left i j) a,
    D.transition (le_max_right i j) b, rfl, rfl⟩

/-- First countability passes from all open stages to their union. -/
instance [∀ i, FirstCountableTopology (D.Stage i)] : FirstCountableTopology D.Space := by
  constructor
  intro x
  obtain ⟨i, y, rfl⟩ := D.exists_stage x
  rw [← (D.isOpenEmbedding_inclusion i).map_nhds_eq]
  infer_instance

/-- Compact neighbourhoods pass from all open stages to their union. -/
instance [∀ i, WeaklyLocallyCompactSpace (D.Stage i)] : WeaklyLocallyCompactSpace D.Space := by
  constructor
  intro x
  obtain ⟨i, y, rfl⟩ := D.exists_stage x
  obtain ⟨K, hKc, hKy⟩ := exists_compact_mem_nhds y
  exact ⟨D.inclusion i '' K, hKc.image (D.continuous_inclusion i),
    (D.isOpenEmbedding_inclusion i).image_mem_nhds.2 hKy⟩

/-- Hausdorffness passes to a linearly ordered union of open stages. -/
instance [∀ i, T2Space (D.Stage i)] : T2Space D.Space := by
  rw [t2Space_iff_disjoint_nhds]
  intro x y hxy
  obtain ⟨i, a, b, rfl, rfl⟩ := D.exists_common_stage x y
  have hab : a ≠ b := fun h ↦ hxy (congrArg (D.inclusion i) h)
  rw [← (D.isOpenEmbedding_inclusion i).map_nhds_eq,
    ← (D.isOpenEmbedding_inclusion i).map_nhds_eq]
  exact (disjoint_map (D.isOpenEmbedding_inclusion i).injective).2 (disjoint_nhds_nhds.2 hab)

/-- Local compactness passes to coherent open unions of locally compact Hausdorff stages. -/
instance [∀ i, T2Space (D.Stage i)] [∀ i, WeaklyLocallyCompactSpace (D.Stage i)] :
    LocallyCompactSpace D.Space := inferInstance

/-- Compact clopen local bases pass from the stages to their union. -/
instance [∀ i, T2Space (D.Stage i)] [∀ i, WeaklyLocallyCompactSpace (D.Stage i)]
    [∀ i, ZeroDimensionalSpace (D.Stage i)] : ZeroDimensionalSpace D.Space := by
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  intro x
  rw [hasBasis_iff]
  intro U
  constructor
  · intro hU
    obtain ⟨i, y, rfl⟩ := D.exists_stage x
    obtain ⟨K, hK, hKU⟩ :=
      ((nhds_basis_compact_isClopen y).map (D.inclusion i)).mem_iff.1
        (((D.isOpenEmbedding_inclusion i).map_nhds_eq y).symm ▸ hU)
    exact ⟨D.inclusion i '' K, ⟨⟨(hK.1.image (D.continuous_inclusion i)).isClosed,
      D.isOpenMap_inclusion i _ hK.2.1.isOpen⟩, mem_image_of_mem _ hK.2.2⟩, hKU⟩
  · rintro ⟨K, ⟨hKo, hxK⟩, hKU⟩
    exact mem_of_superset (hKo.isOpen.mem_nhds hxK) hKU

end Data

end TopologyByExample.CoherentOpenUnion
