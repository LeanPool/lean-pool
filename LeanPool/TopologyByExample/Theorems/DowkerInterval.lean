/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.DowkerProduct

/-!
# The unit interval detects failure of countable paracompactness

A space whose product with the unit interval is normal is countably paracompact.
The reciprocals of positive integers give the required convergent sequence.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TopologyByExample

private def intervalSequence (n : ℕ) : unitInterval :=
  ⟨1 / ((n : ℝ) + 1), by
    constructor
    · positivity
    · apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
      exact le_add_of_nonneg_left (Nat.cast_nonneg n)⟩

private theorem intervalSequence_ne_zero (n : ℕ) : intervalSequence n ≠ 0 := by
  intro h
  have hh := congrArg Subtype.val h
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  exact hp.ne' hh

private theorem tendsto_intervalSequence : Tendsto intervalSequence atTop (𝓝 0) := by
  apply tendsto_subtype_rng.2
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Normality of the product with the unit interval forces countable paracompactness. -/
theorem countablyParacompactSpace_of_normalSpace_prod_unitInterval
    {X : Type*} [TopologicalSpace X] [NormalSpace (X × unitInterval)] :
    CountablyParacompactSpace X :=
  countablyParacompactSpace_of_normalSpace_prod_of_tendsto
    intervalSequence_ne_zero tendsto_intervalSequence

/-- A space that is not countably paracompact has nonnormal product with the unit interval. -/
theorem not_normalSpace_prod_unitInterval_of_not_countablyParacompactSpace
    {X : Type*} [TopologicalSpace X] (h : ¬CountablyParacompactSpace X) :
    ¬NormalSpace (X × unitInterval) := fun _ ↦
  h countablyParacompactSpace_of_normalSpace_prod_unitInterval

end TopologyByExample
