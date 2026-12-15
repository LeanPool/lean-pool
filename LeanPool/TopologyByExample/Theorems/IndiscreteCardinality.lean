/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.Indiscrete
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.WithTopology

/-!
# Cardinalities of indiscrete examples

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section

namespace TopologyByExample.IndiscreteCardinality

/-- Giving a countable set the indiscrete topology preserves its countability. -/
theorem countable (X : Type*) [Countable X] : Countable (WithTopology X ⊤) :=
  (WithTopology.equiv X ⊤).injective.countable

/-- The indiscrete real line has continuum cardinality. -/
theorem real_continuum : CardinalityContinuum (WithTopology ℝ ⊤) := by
  unfold CardinalityContinuum
  rw [Cardinal.mk_congr (WithTopology.equiv ℝ ⊤), Cardinal.mk_real]

/-- The indiscrete real line is uncountable. -/
theorem real_not_countable : ¬ Countable (WithTopology ℝ ⊤) := by
  intro h
  have : Countable ℝ := (WithTopology.equiv ℝ ⊤).symm.injective.countable
  exact not_countable this

end TopologyByExample.IndiscreteCardinality
