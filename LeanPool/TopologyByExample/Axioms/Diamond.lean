/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.RudinPart03
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The diamond principle on the first uncountable ordinal

Diamond is stated as stationary guessing of arbitrary subsets by their initial
segments. Its bounded-set guessing consequence proves CH and supplies a delayed
enumeration of countable subsets, without any topological hypotheses.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Order
open scoped Cardinal Ordinal

namespace TopologyByExample.OrdinalCombinatorics

/-- A small type with the order of the first uncountable ordinal. -/
abbrev OmegaOne := RudinDowker.Index 0

/-- A standard diamond sequence: every subset is guessed on a stationary set of stages. -/
structure DiamondSequence where
  /-- The initial subset guessed at each stage. -/
  guess : OmegaOne → Set OmegaOne
  /-- A guess contains only earlier ordinals. -/
  below : ∀ a, guess a ⊆ Iio a
  /-- Correct initial-segment guesses occur stationarily often. -/
  stationary : ∀ A : Set OmegaOne, IsStationary {a | guess a = A ∩ Iio a}

/-- The diamond principle on the first uncountable ordinal. -/
def Diamond : Prop := Nonempty DiamondSequence

/-- Every countable subset has a strict bound below the first uncountable ordinal. -/
theorem exists_bound_of_countable {A : Set OmegaOne} (hA : A.Countable) :
    ∃ b, A ⊆ Iio b := by
  let := hA.to_subtype
  obtain ⟨b, hb⟩ := RudinDowker.exists_index_above (n := 0)
    (by simpa only [Nat.cast_zero, zero_add] using
      (Cardinal.mk_le_aleph0 (α := A)).trans_lt Cardinal.aleph0_lt_aleph_one)
    (fun a : A ↦ a.val)
  exact ⟨b, fun a ha ↦ hb ⟨a, ha⟩⟩

/-- A diamond sequence guesses every bounded set completely at some later stage. -/
theorem DiamondSequence.guess_bounded (d : DiamondSequence) {A : Set OmegaOne}
    {b : OmegaOne} (hA : A ⊆ Iio b) : ∃ a, b < a ∧ d.guess a = A := by
  obtain ⟨a, ha, hba⟩ := d.stationary A (isClub_Ioi b)
  change b < a at hba
  refine ⟨a, hba, ha.trans (inter_eq_left.2 ?_)⟩
  intro x hx
  change x < a
  exact (show x < b from hA hx).trans hba

/-- Diamond implies the continuum hypothesis. -/
theorem Diamond.continuum_hypothesis (h : Diamond) : Cardinal.continuum.{0} = ℵ₁ := by
  classical
  obtain ⟨d⟩ := h
  let : Infinite OmegaOne := Cardinal.aleph0_le_mk_iff.1 (by
    simpa only [RudinDowker.cardinal_index, Nat.cast_zero, zero_add] using
      Cardinal.aleph0_le_aleph 1)
  let e : ℕ ↪ OmegaOne := Infinite.natEmbedding OmegaOne
  obtain ⟨b, hb⟩ := exists_bound_of_countable (countable_range e)
  have hex (A : Set ℕ) : ∃ a, d.guess a = e '' A := by
    obtain ⟨a, _, ha⟩ := d.guess_bounded ((image_subset_range e A).trans hb)
    exact ⟨a, ha⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro A B hAB
    apply Set.image_injective.mpr e.injective
    exact (hf A).symm.trans (hAB ▸ hf B)
  have hc := Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set_nat, RudinDowker.cardinal_index] at hc
  exact le_antisymm (by simpa only [Nat.cast_zero, zero_add] using hc)
    (Cardinal.aleph_one_le_iff.2 Cardinal.aleph0_lt_continuum)

/-- The guess at a stage, retained only when it is bounded strictly below that stage. -/
def DiamondSequence.delayed (d : DiamondSequence) (a : OmegaOne) : Set OmegaOne := by
  classical
  exact if ∃ b < a, d.guess a ⊆ Iio b then d.guess a else ∅

/-- Every nonempty delayed guess is contained in a strict earlier initial segment. -/
theorem DiamondSequence.delayed_bounded (d : DiamondSequence) (a : OmegaOne) :
    d.delayed a = ∅ ∨ ∃ b < a, d.delayed a ⊆ Iio b := by
  classical
  by_cases h : ∃ b < a, d.guess a ⊆ Iio b
  · right
    simp [delayed, h]
  · exact Or.inl (by simp [delayed, h])

/-- The delayed guesses enumerate every countable subset of the first uncountable ordinal. -/
theorem DiamondSequence.exists_delayed (d : DiamondSequence) {A : Set OmegaOne}
    (hA : A.Countable) : ∃ a, d.delayed a = A := by
  classical
  obtain ⟨b, hb⟩ := exists_bound_of_countable hA
  obtain ⟨a, hba, ha⟩ := d.guess_bounded hb
  refine ⟨a, ?_⟩
  unfold delayed
  split_ifs with hh
  · exact ha
  · exact (hh ⟨b, hba, ha ▸ hb⟩).elim

end TopologyByExample.OrdinalCombinatorics
