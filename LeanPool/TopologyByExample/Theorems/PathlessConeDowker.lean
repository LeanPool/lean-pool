/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.PathlessCone
public import LeanPool.TopologyByExample.Theorems.DowkerProduct
public import LeanPool.TopologyByExample.Theorems.Metacompactness
public import Mathlib.Topology.Order.IsLUB

/-!
# Closed slabs and Dowker obstructions in the pathless cone

Each positive closed slab is a product with a compact interval. Such an
interval contains a nontrivial convergent sequence, so normality of the cone
would force countable paracompactness of the base.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace TopologyByExample.PathlessCone

variable {X : Type*} [TopologicalSpace X]

/-- The product parametrization of a positive closed slab. -/
def slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ)
    (p : X × Icc δ ⊤) : PathlessCone X :=
  of (p.1, ⟨p.2.val, hδ.trans_le p.2.property.1⟩)

/-- A positive slab carries the product topology. -/
theorem isEmbedding_slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    IsEmbedding (slabMap (X := X) δ hδ) := by
  have hsub : Icc δ ⊤ ⊆ Ioi (⊥ : LexicographicHilbertCube) :=
    fun _ ht ↦ hδ.trans_le ht.1
  exact isOpenEmbedding_of.isEmbedding.comp
    ((IsEmbedding.id).prodMap (IsEmbedding.inclusion hsub))

omit [TopologicalSpace X] in
/-- A slab is exactly a height superlevel set. -/
theorem range_slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    range (slabMap (X := X) δ hδ) = {z | δ ≤ height z} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact p.2.property.1
  · intro hz
    cases z with
    | none => exact False.elim (hδ.not_ge hz)
    | some p => exact ⟨(p.1, ⟨p.2.val, hz, le_top⟩), rfl⟩

/-- Positive slabs are closed subspaces of the cone. -/
theorem isClosedEmbedding_slabMap (δ : LexicographicHilbertCube) (hδ : ⊥ < δ) :
    IsClosedEmbedding (slabMap (X := X) δ hδ) := by
  refine ⟨isEmbedding_slabMap δ hδ, ?_⟩
  rw [range_slabMap]
  exact isClosed_le continuous_const continuous_height

/-- A non-countably-paracompact base gives a nonnormal pathless cone. -/
theorem not_normalSpace (hX : ¬CountablyParacompactSpace X) :
    ¬NormalSpace (PathlessCone X) := by
  intro h
  let := h
  obtain ⟨δ, hδ, hδtop⟩ := exists_between (bot_lt_top :
    (⊥ : LexicographicHilbertCube) < ⊤)
  let : NormalSpace (X × Icc δ ⊤) := (isClosedEmbedding_slabMap δ hδ).normalSpace
  obtain ⟨u, _, hu, ht⟩ := exists_seq_strictAnti_tendsto' hδtop
  let v : ℕ → Icc δ ⊤ := fun n ↦ ⟨u n, (hu n).1.le, (hu n).2.le⟩
  let z : Icc δ ⊤ := ⟨δ, le_rfl, le_top⟩
  apply hX
  apply countablyParacompactSpace_of_normalSpace_prod_of_tendsto (y := v) (z := z)
  · intro n hn
    exact (hu n).1.ne' (congrArg Subtype.val hn)
  · exact tendsto_subtype_rng.mpr ht

/-- Failure of countable metacompactness passes from the closed base to the cone. -/
theorem not_countablyMetacompactSpace (hX : ¬CountablyMetacompactSpace X) :
    ¬CountablyMetacompactSpace (PathlessCone X) := by
  intro h
  let := h
  exact hX isClosedEmbedding_base.countablyMetacompactSpace

/-- Normality of the cone forces countable paracompactness of its original space. -/
theorem countablyParacompactSpace_of_normalSpace [NormalSpace (PathlessCone X)] :
    CountablyParacompactSpace X := by
  by_contra h
  exact not_normalSpace h inferInstance

/-- Countable metacompactness passes to the closed top-height copy. -/
theorem countablyMetacompactSpace_of [CountablyMetacompactSpace (PathlessCone X)] :
    CountablyMetacompactSpace X := isClosedEmbedding_base.countablyMetacompactSpace

end TopologyByExample.PathlessCone
