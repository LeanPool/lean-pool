/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import LeanPool.TopologyByExample.Operators.OpenExtension
public import LeanPool.TopologyByExample.Operators.ClosedExtension
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import LeanPool.TopologyByExample.Spaces.DiscreteReals
public import LeanPool.TopologyByExample.Spaces.OmegaOne

/-!
# Cardinal upper bounds under constructions

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section
open Cardinal
namespace TopologyByExample
universe u
variable {X Y : Type u}

private theorem aleph0_le_two_power_continuum : ℵ₀ ≤ (2 : Cardinal.{u}) ^ 𝔠 :=
  aleph0_le_continuum.trans (cantor 𝔠).le

/-- Finite sums preserve the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_sum (hX : CardinalityAtMostTwoToContinuum X)
    (hY : CardinalityAtMostTwoToContinuum Y) : CardinalityAtMostTwoToContinuum (X ⊕ Y) := by
  unfold CardinalityAtMostTwoToContinuum at *
  rw [mk_sum, lift_id, lift_id]
  exact (add_le_add hX hY).trans_eq (add_eq_self aleph0_le_two_power_continuum)

/-- Finite products preserve the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_prod (hX : CardinalityAtMostTwoToContinuum X)
    (hY : CardinalityAtMostTwoToContinuum Y) : CardinalityAtMostTwoToContinuum (X × Y) := by
  unfold CardinalityAtMostTwoToContinuum at *
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' hX hY).trans_eq (mul_eq_self aleph0_le_two_power_continuum)

/-- Countable powers preserve the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_power (hX : CardinalityAtMostTwoToContinuum X) :
    CardinalityAtMostTwoToContinuum (ℕ → X) := by
  unfold CardinalityAtMostTwoToContinuum at *
  rw [mk_arrow, mk_nat, lift_aleph0, lift_uzero]
  calc
    #X ^ ℵ₀ ≤ (2 ^ 𝔠) ^ ℵ₀ := power_le_power_right hX
    _ = 2 ^ 𝔠 := by rw [← power_mul, continuum_mul_aleph0]

/-- Adding a point preserves the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_option (hX : CardinalityAtMostTwoToContinuum X) :
    CardinalityAtMostTwoToContinuum (Option X) := by
  unfold CardinalityAtMostTwoToContinuum at *
  rw [mk_option]
  exact (add_le_add hX (one_le_aleph0.trans aleph0_le_two_power_continuum)).trans_eq
    (add_eq_self aleph0_le_two_power_continuum)

/-- Open extensions preserve the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_openExtension
    (hX : CardinalityAtMostTwoToContinuum X) :
    CardinalityAtMostTwoToContinuum (OpenExtension X) :=
  cardinalityAtMostTwoToContinuum_option hX

/-- Closed extensions preserve the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_closedExtension
    (hX : CardinalityAtMostTwoToContinuum X) :
    CardinalityAtMostTwoToContinuum (ClosedExtension X) :=
  cardinalityAtMostTwoToContinuum_option hX

/-- Adjoining the point at infinity preserves the upper cardinal bound. -/
theorem cardinalityAtMostTwoToContinuum_onePoint (hX : CardinalityAtMostTwoToContinuum X) :
    CardinalityAtMostTwoToContinuum (OnePoint X) :=
  cardinalityAtMostTwoToContinuum_option hX

/-- The discrete real line has continuum cardinality. -/
theorem discreteReals_cardinalityContinuum : CardinalityContinuum (WithDiscreteTopology ℝ) := by
  unfold CardinalityContinuum
  rw [mk_congr (WithTopology.equiv ℝ ⊥), mk_real]

/-- The first uncountable ordinal has cardinality at most continuum. -/
theorem omegaOne_cardinal_le_continuum : #OmegaOne ≤ 𝔠 := by
  change #(Ordinal.ToType (Ordinal.omega 1)) ≤ 𝔠
  rw [mk_toType, Ordinal.card_omega]
  exact aleph_one_le_continuum

/-- The first uncountable ordinal satisfies the upper chart bound. -/
theorem omegaOne_cardinalityAtMostTwoToContinuum : CardinalityAtMostTwoToContinuum OmegaOne :=
  omegaOne_cardinal_le_continuum.trans (cantor 𝔠).le

end TopologyByExample
