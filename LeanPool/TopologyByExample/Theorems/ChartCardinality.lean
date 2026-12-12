/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Cardinality predicates from the book charts

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Cardinal

namespace TopologyByExample

universe u v

/-- The underlying set has cardinality strictly smaller than the continuum. -/
def CardinalityLessThanContinuum (X : Type u) : Prop := #X < 𝔠

/-- The underlying set has cardinality equal to the continuum. -/
def CardinalityContinuum (X : Type u) : Prop := #X = 𝔠

/-- The underlying set has cardinality at most the cardinality of the power set of the reals. -/
def CardinalityAtMostTwoToContinuum (X : Type u) : Prop := #X ≤ 2 ^ 𝔠

variable {X : Type u} {Y : Type v}

/-- Every countable set has cardinality smaller than the continuum. -/
theorem countable_cardinalityLessThanContinuum [Countable X] :
    CardinalityLessThanContinuum X :=
  mk_le_aleph0.trans_lt aleph0_lt_continuum

/-- A cardinal smaller than the continuum is at most two to the continuum. -/
theorem cardinalityLessThanContinuum_atMost (h : CardinalityLessThanContinuum X) :
    CardinalityAtMostTwoToContinuum X :=
  h.le.trans (cantor 𝔠).le

/-- A set of continuum cardinality has cardinality at most two to the continuum. -/
theorem cardinalityContinuum_atMost (h : CardinalityContinuum X) :
    CardinalityAtMostTwoToContinuum X := by
  change #X ≤ 2 ^ 𝔠
  rw [h]
  exact (cantor 𝔠).le

/-- Continuum cardinality excludes cardinality smaller than the continuum. -/
theorem cardinalityContinuum_not_less (h : CardinalityContinuum X) :
    ¬ CardinalityLessThanContinuum X := by
  change ¬ #X < 𝔠
  rw [h]
  exact lt_irrefl _

variable [TopologicalSpace X] [TopologicalSpace Y]

/-- Cardinality smaller than the continuum is invariant under homeomorphism. -/
theorem cardinalityLessThanContinuum_iff (e : X ≃ₜ Y) :
    CardinalityLessThanContinuum X ↔ CardinalityLessThanContinuum Y := by
  have h := e.toEquiv.lift_cardinal_eq
  simpa [CardinalityLessThanContinuum] using
    (show (lift.{v} #X < 𝔠) ↔ (lift.{u} #Y < 𝔠) by rw [h])

/-- Continuum cardinality is invariant under homeomorphism. -/
theorem cardinalityContinuum_iff (e : X ≃ₜ Y) :
    CardinalityContinuum X ↔ CardinalityContinuum Y := by
  have h := e.toEquiv.lift_cardinal_eq
  have h' : (lift.{v} #X = lift.{v} (𝔠 : Cardinal.{u})) ↔
      (lift.{u} #Y = lift.{u} (𝔠 : Cardinal.{v})) := by
    simp only [lift_continuum]
    rw [h]
  simpa only [lift_inj, CardinalityContinuum] using h'

/-- Cardinality at most two to the continuum is invariant under homeomorphism. -/
theorem cardinalityAtMostTwoToContinuum_iff (e : X ≃ₜ Y) :
    CardinalityAtMostTwoToContinuum X ↔ CardinalityAtMostTwoToContinuum Y := by
  have h := e.toEquiv.lift_cardinal_eq
  have h' : (lift.{v} #X ≤ lift.{v} (2 ^ 𝔠 : Cardinal.{u})) ↔
      (lift.{u} #Y ≤ lift.{u} (2 ^ 𝔠 : Cardinal.{v})) := by
    simp only [lift_power, lift_ofNat, lift_continuum]
    rw [h]
  simpa only [lift_le, CardinalityAtMostTwoToContinuum] using h'

end TopologyByExample
