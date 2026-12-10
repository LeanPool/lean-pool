/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Instances.Real.Lemmas
public import LeanPool.TopologyByExample.Theorems.Connectedness
public import LeanPool.TopologyByExample.Theorems.WithTopology

/-!
# The real numbers with the discrete topology are not Lindelöf

`WithDiscreteTopology ℝ` is a copy of `ℝ` carrying the discrete topology. It is uncountable
(`TopologyByExample.DiscreteReals.not_countable`). A discrete Lindelöf space is countable, so this
space is not Lindelöf.

Its metrizability is found by instance search (every discrete space is metrizable).

The space is not connected (`TopologyByExample.DiscreteReals.not_preconnectedSpace`): it is
nontrivial and totally disconnected.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

namespace TopologyByExample.DiscreteReals

/-- The real numbers with the discrete topology are uncountable. -/
theorem not_countable : ¬Countable (WithDiscreteTopology ℝ) := fun _ ↦ by
  have : Countable ℝ := Function.Injective.countable (f := WithTopology.toTopology ⊥)
    fun _ _ h ↦ by cases h; rfl
  exact Cardinal.not_countable_real (Set.countable_univ_iff.2 this)

/-- The real numbers with the discrete topology do not form a Lindelöf space. -/
theorem not_lindelofSpace : ¬LindelofSpace (WithDiscreteTopology ℝ) := fun _ ↦
  not_countable countable_of_Lindelof_of_discrete

/-- The discrete space `ℝ` is not connected. -/
theorem not_preconnectedSpace : ¬PreconnectedSpace (WithDiscreteTopology ℝ) :=
  not_preconnectedSpace_of_nontrivial

end TopologyByExample.DiscreteReals
