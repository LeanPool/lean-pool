/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.OmegaOne
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.DiscreteSubset
public import LeanPool.TopologyByExample.Theorems.WithTopology

/-!
# Discrete source representatives of larger cardinality

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section
open Set Cardinal Order Topology
namespace TopologyByExample.DiscreteSourceCardinalities

/-- The discrete power set of the reals. -/
abbrev PowerSetReals := WithDiscreteTopology (Set ℝ)

/-- The power set example has cardinality two to continuum. -/
theorem powerSetReals_cardinal : #PowerSetReals = 2 ^ 𝔠 := by
  rw [mk_congr (WithTopology.equiv (Set ℝ) ⊥), mk_set, mk_real]

/-- The power set example is uncountable. -/
theorem powerSetReals_uncountable : Uncountable PowerSetReals := by
  rw [← aleph0_lt_mk_iff, powerSetReals_cardinal]
  exact aleph0_lt_continuum.trans (cantor 𝔠)

/-- The power set example is larger than continuum. -/
theorem powerSetReals_not_continuum : ¬ CardinalityContinuum PowerSetReals := by
  unfold CardinalityContinuum
  rw [powerSetReals_cardinal]
  exact (cantor 𝔠).ne'

/-- The power set example is not smaller than continuum. -/
theorem powerSetReals_not_less : ¬ CardinalityLessThanContinuum PowerSetReals := by
  unfold CardinalityLessThanContinuum
  rw [powerSetReals_cardinal]
  exact not_lt_of_ge (cantor 𝔠).le

/-- The power set example attains the upper chart bound. -/
theorem powerSetReals_atMost : CardinalityAtMostTwoToContinuum PowerSetReals := by
  unfold CardinalityAtMostTwoToContinuum
  exact powerSetReals_cardinal.le

/-- Successors of nonzero limit countable ordinals, with the induced topology. -/
abbrev OrdinalSpace := {x : OmegaOne // ∃ a, IsSuccLimit a ∧ x = succ a}

/-- Successor points of omega one are isolated. -/
theorem isOpen_singleton_succ (a : OmegaOne) : IsOpen ({succ a} : Set OmegaOne) := by
  have hs : ({succ a} : Set OmegaOne) = Ioi a ∩ Iic (succ a) := by
    ext x
    simp only [mem_singleton_iff, mem_inter_iff, mem_Ioi, mem_Iic, ← succ_le_iff]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  rw [hs]
  exact isOpen_Ioi.inter (OmegaOne.isOpen_Iic _)

/-- The ordinal subspace is discrete. -/
instance ordinalSpace_discrete : DiscreteTopology OrdinalSpace := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨a, _, ha⟩ := x.property
  have he : ({x} : Set OrdinalSpace) = Subtype.val ⁻¹' ({succ a} : Set OmegaOne) := by
    ext y
    simp only [mem_singleton_iff, mem_preimage]
    exact ⟨fun h => h ▸ ha, fun h => Subtype.ext (h.trans ha.symm)⟩
  rw [he]
  exact (isOpen_singleton_succ a).preimage continuous_subtype_val

/-- Limit countable ordinals occur above every countable ordinal. -/
theorem exists_limit_above (b : OmegaOne) : ∃ a, IsSuccLimit a ∧ b < a := by
  have hu : ¬ BddAbove (Ioi b) := by
    rintro ⟨c, hc⟩
    have hx : max b c < succ (max b c) := lt_succ _
    exact (not_le_of_gt ((le_max_right b c).trans_lt hx))
      (hc ((le_max_left b c).trans_lt hx))
  obtain ⟨a, ha, hh⟩ := OmegaOne.exists_isSuccLimit_of_not_bddAbove hu hu
  have hbot : (⊥ : OmegaOne) < a := bot_lt_iff_ne_bot.mpr (by
    intro h; exact ha.not_isMin (h ▸ isMin_bot))
  obtain ⟨c, hc, _, hca⟩ := (hh ⊥ hbot).1
  exact ⟨a, ha, hc.trans hca⟩

/-- The ordinal subspace is uncountable. -/
theorem ordinalSpace_uncountable : Uncountable OrdinalSpace := by
  constructor
  intro h
  have hc : (range (Subtype.val : OrdinalSpace → OmegaOne)).Countable := countable_range _
  obtain ⟨b, hb⟩ := OmegaOne.bddAbove_of_countable hc
  obtain ⟨a, ha, hba⟩ := exists_limit_above b
  have hs : succ a ≤ b := hb (mem_range_self (⟨succ a, a, ha, rfl⟩ : OrdinalSpace))
  exact (not_le_of_gt (hba.trans (lt_succ a))) hs

/-- The ordinal subspace has cardinality aleph one. -/
theorem ordinalSpace_cardinal : #OrdinalSpace = ℵ₁ := by
  apply le_antisymm
  · have h := mk_le_of_injective (Subtype.val_injective :
      Function.Injective (Subtype.val : OrdinalSpace → OmegaOne))
    change #OrdinalSpace ≤ #(Ordinal.ToType (Ordinal.omega 1)) at h
    simpa only [mk_toType, Ordinal.card_omega] using h
  · let : Uncountable OrdinalSpace := ordinalSpace_uncountable
    exact aleph_one_le_iff.mpr aleph0_lt_mk

/-- The ordinal subspace has continuum cardinality under CH. -/
theorem ordinalSpace_continuum_of_ch (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    CardinalityContinuum OrdinalSpace :=
  ordinalSpace_cardinal.trans h.symm

/-- Without CH the ordinal subspace is smaller than continuum. -/
theorem ordinalSpace_less_of_not_ch (h : (𝔠 : Cardinal.{0}) ≠ ℵ₁) :
    CardinalityLessThanContinuum OrdinalSpace := by
  unfold CardinalityLessThanContinuum
  rw [ordinalSpace_cardinal]
  exact lt_of_le_of_ne aleph_one_le_continuum (Ne.symm h)

/-- Under CH the ordinal subspace is not smaller than continuum. -/
theorem ordinalSpace_not_less_of_ch (h : (𝔠 : Cardinal.{0}) = ℵ₁) :
    ¬ CardinalityLessThanContinuum OrdinalSpace :=
  cardinalityContinuum_not_less (ordinalSpace_continuum_of_ch h)

/-- Without CH the ordinal subspace does not have continuum cardinality. -/
theorem ordinalSpace_not_continuum_of_not_ch (h : (𝔠 : Cardinal.{0}) ≠ ℵ₁) :
    ¬ CardinalityContinuum OrdinalSpace := by
  unfold CardinalityContinuum
  rw [ordinalSpace_cardinal]
  exact Ne.symm h

/-- The ordinal subspace has cardinality at most continuum. -/
theorem ordinalSpace_le_continuum : #OrdinalSpace ≤ 𝔠 := by
  apply (mk_le_of_injective (Subtype.val_injective :
    Function.Injective (Subtype.val : OrdinalSpace → OmegaOne))).trans
  change #(Ordinal.ToType (Ordinal.omega 1)) ≤ 𝔠
  rw [mk_toType, Ordinal.card_omega]
  exact aleph_one_le_continuum

/-- The ordinal subspace satisfies the upper chart bound. -/
theorem ordinalSpace_atMost : CardinalityAtMostTwoToContinuum OrdinalSpace :=
  ordinalSpace_le_continuum.trans (cantor 𝔠).le

end TopologyByExample.DiscreteSourceCardinalities
