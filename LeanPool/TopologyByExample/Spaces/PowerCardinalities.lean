/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import LeanPool.TopologyByExample.Spaces.CantorSet
public import LeanPool.TopologyByExample.Spaces.BaireSpace
public import LeanPool.TopologyByExample.Spaces.RationalsPower
public import LeanPool.TopologyByExample.Spaces.OmegaOnePower
public import LeanPool.TopologyByExample.Spaces.DoubleArrow
public import LeanPool.TopologyByExample.Theorems.CardinalityTransfers

/-!
# Continuum cardinalities of powers and the double arrow

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
open Cardinal
namespace TopologyByExample.PowerCardinalities

/-- A countable power of an infinite set of size at most continuum has size continuum. -/
theorem power_of_infinite {X : Type*} [Infinite X] (h : #X ≤ 𝔠) :
    CardinalityContinuum (ℕ → X) := by
  unfold CardinalityContinuum
  rw [mk_arrow, mk_nat, lift_aleph0, lift_uzero]
  apply le_antisymm
  · exact (power_le_power_right h).trans_eq continuum_power_aleph0
  · exact aleph0_power_aleph0 ▸ power_le_power_right (aleph0_le_mk X)

/-- Countable powers preserve continuum cardinality. -/
theorem power {X : Type*} (h : CardinalityContinuum X) : CardinalityContinuum (ℕ → X) := by
  unfold CardinalityContinuum at *
  rw [mk_arrow, mk_nat, lift_aleph0, lift_uzero, h, continuum_power_aleph0]

/-- The Cantor space has cardinality continuum. -/
theorem cantor : CardinalityContinuum (ℕ → Bool) := by
  unfold CardinalityContinuum
  rw [← power_def, mk_bool, mk_nat, two_power_aleph0]

/-- Baire space has cardinality continuum. -/
theorem baire : CardinalityContinuum (ℕ → ℕ) := by
  apply power_of_infinite
  rw [mk_nat]
  exact aleph0_le_continuum

/-- The countable power of the rationals has cardinality continuum. -/
theorem rationals : CardinalityContinuum (ℕ → ℚ) :=
  power_of_infinite ((mk_le_aleph0).trans aleph0_le_continuum)

/-- The countable power of the reals has cardinality continuum. -/
theorem reals : CardinalityContinuum (ℕ → ℝ) := power mk_real

/-- The Hilbert cube has cardinality continuum. -/
theorem hilbertCube : CardinalityContinuum (ℕ → unitInterval) := power mk_unitInterval

/-- The countable power of the discrete reals has cardinality continuum. -/
theorem baireMetric : CardinalityContinuum (ℕ → WithDiscreteTopology ℝ) :=
  power discreteReals_cardinalityContinuum

/-- The countable power of the first uncountable ordinal has cardinality continuum. -/
theorem omegaOne : CardinalityContinuum (ℕ → OmegaOne) :=
  power_of_infinite omegaOne_cardinal_le_continuum

/-- The double-arrow space has cardinality continuum. -/
theorem doubleArrow : CardinalityContinuum DoubleArrow := by
  unfold CardinalityContinuum
  apply le_antisymm
  · have h := mk_set_le (Set.Icc DoubleArrow.leftEnd DoubleArrow.rightEnd)
    have he : #(unitInterval ×ₗ Bool) ≤ 𝔠 := by
      change #(unitInterval × Bool) ≤ 𝔠
      rw [mk_prod, lift_uzero, lift_uzero, mk_unitInterval, mk_bool]
      exact (mul_le_mul' le_rfl ((natCast_le_aleph0 (n := 2)).trans aleph0_le_continuum)).trans_eq
        continuum_mul_self
    exact h.trans he
  · simpa only [mk_unitInterval] using mk_le_of_surjective DoubleArrow.surjective_proj

end TopologyByExample.PowerCardinalities
