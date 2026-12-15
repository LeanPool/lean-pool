/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerBaireSections
public import LeanPool.TopologyByExample.Theorems.MillerVerticalFibres
public import LeanPool.TopologyByExample.Theorems.DenseCompleteGDelta
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The non-completeness obstruction in the Miller plane continuum

A dense subset of the actual planar continuum which meets each composant
in a countable set cannot be a G-delta, and therefore cannot be completely
metrizable. The proof uses its literal open Cantor strip: some vertical
section of a dense G-delta is uncountable, whereas an entire vertical fibre
lies in one composant.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample.MillerPlane

/-- The open height interval in the literal Cantor strip. -/
abbrev OpenVerticalHeight := Ioo (-1 : ℝ) 1

/-- The literal open Cantor strip as a map into the actual plane continuum. -/
def openVerticalPoint (p : cantorSet × OpenVerticalHeight) : carrier :=
  verticalPoint p.1 ⟨p.2.val, p.2.property.1.le, p.2.property.2.le⟩

/-- Literal open strip coordinates vary continuously. -/
theorem continuous_openVerticalPoint : Continuous openVerticalPoint := by
  apply Continuous.subtype_mk
  change Continuous (fun p : cantorSet × OpenVerticalHeight ↦ ((p.1 : ℝ), (p.2 : ℝ)))
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

/-- The range of the open strip is exactly the open central height band. -/
theorem range_openVerticalPoint :
    range openVerticalPoint = {p : carrier | p.val.2 ∈ Ioo (-1 : ℝ) 1} := by
  ext p
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact y.property
  · intro hy
    have hx := fst_mem_cantorSet p.property ⟨hy.1.le, hy.2.le⟩
    exact ⟨(⟨p.val.1, hx⟩, ⟨p.val.2, hy⟩), Subtype.ext (Prod.eta p.val)⟩

/-- The literal open Cantor strip is open embedded in the plane continuum. -/
theorem isOpenEmbedding_openVerticalPoint : IsOpenEmbedding openVerticalPoint := by
  refine ⟨?_, ?_⟩
  · apply IsEmbedding.of_comp continuous_openVerticalPoint continuous_subtype_val
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  · rw [range_openVerticalPoint]
    exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)

/-- No dense G-delta in the plane continuum can have all vertical sections countable. -/
theorem not_isGδ_of_dense_countable_vertical_sections {S : Set carrier}
    (hSd : Dense S)
    (hSc : ∀ x : cantorSet, ((fun y : OpenVerticalHeight ↦
      openVerticalPoint (x, y)) ⁻¹' S).Countable) : ¬IsGδ S := by
  intro hSg
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let : Nonempty cantorSet := ⟨⟨0, zero_mem_cantorSet⟩⟩
  let : BaireSpace OpenVerticalHeight := isOpen_Ioo.baireSpace
  let : ConnectedSpace OpenVerticalHeight :=
    isConnected_iff_connectedSpace.mp (isConnected_Ioo (by norm_num))
  let : Nontrivial OpenVerticalHeight := ⟨⟨⟨0, by norm_num⟩, ⟨1 / 2, by norm_num⟩,
    by intro h; have := congrArg Subtype.val h; norm_num at this⟩⟩
  obtain ⟨x, hx⟩ := BaireSections.exists_uncountable_section
    (hSg.preimage continuous_openVerticalPoint)
    (hSd.preimage isOpenEmbedding_openVerticalPoint.isOpenMap)
  exact hx (hSc x)

/-- Countable intersections with composants force all literal vertical sections to be countable. -/
theorem countable_vertical_sections_of_countable_composant_intersections {S : Set carrier}
    (hSc : ∀ p : carrier, (S ∩ composant p).Countable) (x : cantorSet) :
    ((fun y : OpenVerticalHeight ↦ openVerticalPoint (x, y)) ⁻¹' S).Countable := by
  have hf : Function.Injective (fun y : OpenVerticalHeight ↦ openVerticalPoint (x, y)) := by
    intro y z h
    exact Subtype.ext (congrArg (fun p : carrier ↦ p.val.2) h)
  apply ((hSc (verticalPoint x ⟨0, by norm_num⟩)).preimage hf).mono
  intro y hy
  exact ⟨hy, verticalPoint_mem_composant x _ _⟩

/-- A dense subset meeting every composant countably cannot be a G-delta. -/
theorem not_isGδ_of_dense_countable_composant_intersections {S : Set carrier}
    (hSd : Dense S) (hSc : ∀ p : carrier, (S ∩ composant p).Countable) : ¬IsGδ S :=
  not_isGδ_of_dense_countable_vertical_sections hSd
    (countable_vertical_sections_of_countable_composant_intersections hSc)

/-- A dense subset meeting every composant countably is not completely metrizable. -/
theorem not_isCompletelyMetrizableSpace_of_dense_countable_composant_intersections
    {S : Set carrier} (hSd : Dense S)
    (hSc : ∀ p : carrier, (S ∩ composant p).Countable) :
    ¬IsCompletelyMetrizableSpace S := by
  intro h
  exact not_isGδ_of_dense_countable_composant_intersections hSd hSc
    (isGδ_of_dense_of_completelyMetrizable hSd)

end TopologyByExample.MillerPlane
