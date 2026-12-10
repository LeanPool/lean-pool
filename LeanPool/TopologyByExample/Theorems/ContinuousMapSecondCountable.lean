/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countability of spaces of continuous maps

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section
namespace TopologyByExample
open TopologicalSpace

/-- Continuous maps from a locally compact second-countable space to a second-countable
space form a second-countable separable space in the compact-open topology. -/
theorem continuousMap_secondCountable_separable {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology X]
    [LocallyCompactSpace X] [SecondCountableTopology Y] :
    SecondCountableTopology C(X, Y) ∧ SeparableSpace C(X, Y) :=
  ⟨inferInstance, inferInstance⟩

end TopologyByExample
