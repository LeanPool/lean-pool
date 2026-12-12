/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Composants
public import LeanPool.TopologyByExample.Theorems.CardinalityBounds
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Countable avoidance and the quotient of composants

The compact exhaustion makes every composant of an indecomposable metric
continuum meagre. Countably many occupied composants consequently leave a
dense complement. The actual quotient by sharing a composant is uncountable;
under the continuum hypothesis it has exactly continuum cardinality.

This file was written by Codex (OpenAI's AI model) working under the direction
of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
noncomputable section

open Set Topology TopologicalSpace Cardinal

namespace TopologyByExample

universe u

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [PreconnectedSpace X]

/-- A composant is a countable union of nowhere-dense compact subcontinua. -/
theorem IndecomposableSpace.isMeagre_composant (hX : IndecomposableSpace X) (x : X) :
    IsMeagre (composant x) := by
  rw [composant_eq_iUnion]
  exact isMeagre_iUnion fun U ↦
    (hX.isNowhereDense (isCompact_composantPiece x U) isPreconnected_connectedComponentIn
      (composantPiece_ne_univ x U)).isMeagre

/-- Countably many occupied composants have dense complement. -/
theorem IndecomposableSpace.dense_compl_composants (hX : IndecomposableSpace X)
    {D : Set X} (hD : D.Countable) : Dense (⋃ x ∈ D, composant x)ᶜ :=
  dense_of_mem_residual (isMeagre_biUnion hD fun x _ ↦ hX.isMeagre_composant x)

/-- Every nonempty open set contains a point outside all countably many occupied composants. -/
theorem IndecomposableSpace.exists_new_composant (hX : IndecomposableSpace X)
    {D U : Set X} (hD : D.Countable) (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, ∀ y ∈ D, x ∉ composant y := by
  obtain ⟨x, hx, hxU⟩ := (hX.dense_compl_composants hD).exists_mem_open hU hUne
  exact ⟨x, hxU, fun y hy hc ↦ hx (mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨hy, hc⟩⟩)⟩

variable [Nontrivial X]

/-- Sharing a proper subcontinuum is an equivalence relation in an indecomposable continuum. -/
def IndecomposableSpace.composantSetoid (hX : IndecomposableSpace X) : Setoid X where
  r x y := y ∈ composant x
  iseqv := ⟨mem_composant_self, fun h ↦ mem_composant_symm h,
    fun h₁ h₂ ↦ hX.mem_composant_trans h₁ h₂⟩

/-- The actual type of distinct composants. -/
abbrev IndecomposableSpace.Composants (hX : IndecomposableSpace X) :=
  Quotient hX.composantSetoid

/-- A countable list cannot exhaust the distinct composants. -/
theorem IndecomposableSpace.not_countable_composants (hX : IndecomposableSpace X) :
    ¬Countable hX.Composants := by
  intro hc
  let : Countable hX.Composants := hc
  let representative : hX.Composants → X := Quotient.out
  obtain ⟨x, _, hx⟩ := hX.exists_new_composant (countable_range representative)
    isOpen_univ (Set.univ_nonempty : (univ : Set X).Nonempty)
  let q : hX.Composants := Quotient.mk _ x
  apply hx (representative q) (mem_range_self q)
  exact Quotient.exact (Quotient.out_eq q)

/-- Under CH the distinct composants have exactly continuum cardinality. -/
theorem IndecomposableSpace.cardinal_composants_of_ch (hX : IndecomposableSpace X)
    (hCH : continuum.{u} = ℵ₁) : #hX.Composants = continuum := by
  apply le_antisymm
  · exact (mk_le_of_surjective (Quotient.mk_surjective (s := hX.composantSetoid))).trans
      cardinal_mk_le_continuum_of_secondCountable_t0
  · rw [hCH, aleph_one_le_iff]
    exact not_le.mp fun hc ↦ hX.not_countable_composants (mk_le_aleph0_iff.mp hc)

end TopologyByExample
