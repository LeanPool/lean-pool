/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.MillerVerticalFibres

/-!
# Composants have meagre horizontal projections in the literal strip

A compact subset of one composant projects to a closed nowhere-dense set of
Cantor coordinates. If its projection contained an open Cantor set, saturation
of every vertical fibre would put a nonempty open strip in that composant,
contradicting its empty interior. The canonical compact exhaustion then makes
the projection of a whole composant meagre, and the same holds for countably
many occupied composants.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology

namespace TopologyByExample.MillerPlane

/-- Horizontal Cantor coordinates whose literal vertical fibre meets a specified carrier subset. -/
def stripProjection (A : Set carrier) : Set cantorSet :=
  Prod.fst '' ((fun p : cantorSet × VerticalHeight ↦ verticalPoint p.1 p.2) ⁻¹' A)

/-- The horizontal projection of a compact carrier subset inside the strip is compact. -/
theorem isCompact_stripProjection {A : Set carrier} (hA : IsCompact A) :
    IsCompact (stripProjection A) := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  exact (hA.isClosed.preimage continuous_verticalPoint).isCompact.image continuous_fst

/-- Projection is monotone in the carrier subset. -/
theorem stripProjection_mono {A B : Set carrier} (hAB : A ⊆ B) :
    stripProjection A ⊆ stripProjection B := image_mono (preimage_mono hAB)

/-- A compact set in one composant has nowhere-dense horizontal projection. -/
theorem isNowhereDense_stripProjection {A : Set carrier} (hA : IsCompact A)
    {p : carrier} (hAp : A ⊆ composant p) : IsNowhereDense (stripProjection A) := by
  rw [IsNowhereDense, (isCompact_stripProjection hA).isClosed.closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let O : Set carrier := (fun q : cantorSet × VerticalHeight ↦ verticalPoint q.1 q.2) ''
    (interior (stripProjection A) ×ˢ {y : VerticalHeight | (y : ℝ) ∈ Ioo (-1 : ℝ) 1})
  have hOo : IsOpen O := isOpen_verticalStrip isOpen_interior
  have hOne : O.Nonempty := by
    refine ⟨verticalPoint x ⟨0, by norm_num⟩, ?_⟩
    exact ⟨(x, ⟨0, by norm_num⟩), ⟨hx, by norm_num⟩, rfl⟩
  have hOsub : O ⊆ composant p := by
    rintro z ⟨⟨u, v⟩, ⟨hu, _⟩, rfl⟩
    have huA : u ∈ stripProjection A := interior_subset hu
    obtain ⟨⟨s, t⟩, hst, hsu⟩ := huA
    change s = u at hsu
    subst s
    exact vertical_fibre_saturated (hAp hst) v
  have hOi : O ⊆ interior (composant p) := interior_maximal hOsub hOo
  rw [indecomposable_carrier.interior_composant_eq_empty p] at hOi
  exact hOne.ne_empty (subset_empty_iff.mp hOi)

/-- Strip projection commutes with arbitrary unions. -/
theorem stripProjection_iUnion {ι : Sort*} (A : ι → Set carrier) :
    stripProjection (⋃ i, A i) = ⋃ i, stripProjection (A i) := by
  simp only [stripProjection, preimage_iUnion, image_iUnion]

/-- The horizontal projection of a whole composant is meagre in Cantor space. -/
theorem isMeagre_stripProjection_composant (p : carrier) :
    IsMeagre (stripProjection (composant p)) := by
  rw [composant_eq_iUnion, stripProjection_iUnion]
  apply isMeagre_iUnion
  intro U
  apply (isNowhereDense_stripProjection (p := p) (isCompact_composantPiece p U) ?_).isMeagre
  intro z hz
  rw [composant_eq_iUnion]
  exact mem_iUnion.mpr ⟨U, hz⟩

/-- Countably many occupied composants have meagre combined horizontal projection. -/
theorem isMeagre_stripProjection_composants {D : Set carrier} (hD : D.Countable) :
    IsMeagre (stripProjection (⋃ p ∈ D, composant p)) := by
  simp only [stripProjection_iUnion]
  exact isMeagre_biUnion hD fun p _ ↦ isMeagre_stripProjection_composant p

/-- Every nonempty open Cantor window has a fibre missing all countably many occupied composants. -/
theorem exists_vertical_fibre_avoiding_composants {D : Set carrier} (hD : D.Countable)
    {U : Set cantorSet} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, ∀ p ∈ D, ∀ y : VerticalHeight, verticalPoint x y ∉ composant p := by
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  have hd := dense_of_mem_residual (isMeagre_stripProjection_composants hD)
  obtain ⟨x, hx, hxU⟩ := hd.exists_mem_open hU hUne
  refine ⟨x, hxU, ?_⟩
  intro p hp y hy
  apply hx
  exact ⟨(x, y), mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨hp, hy⟩⟩, rfl⟩

end TopologyByExample.MillerPlane
