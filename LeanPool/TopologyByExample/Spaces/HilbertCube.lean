/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.Metrizable.Basic

/-!
# The Hilbert cube

The Hilbert cube is the countable power `ℕ → unitInterval` of the unit interval. Its row of
properties follows from the transfer theorems of the countable power; this file proves the results
about it shown on its page:

* `TopologyByExample.HilbertCube.exists_continuous_surjective_cantor`: it is a continuous image of
  the Cantor set;
* `TopologyByExample.HilbertCube.exists_isEmbedding`: every separable metrizable space embeds in
  it (Urysohn's embedding theorem).

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Topology TopologicalSpace

namespace TopologyByExample

namespace HilbertCube

/-- The Hilbert cube is a continuous image of the Cantor set `ℕ → Bool`. -/
theorem exists_continuous_surjective_cantor :
    ∃ f : (ℕ → Bool) → (ℕ → unitInterval), Continuous f ∧ Function.Surjective f :=
  ⟨cantorToHilbert, cantorToHilbert_continuous, cantorToHilbert_surjective⟩

/-- Every separable metrizable space embeds in the Hilbert cube. -/
theorem exists_isEmbedding (X : Type*) [TopologicalSpace X] [MetrizableSpace X]
    [SeparableSpace X] : ∃ F : X → ℕ → unitInterval, IsEmbedding F := by
  let := metrizableSpaceMetric X
  exact Metric.PiNatEmbed.exists_embedding_to_hilbert_cube

end HilbertCube

end TopologyByExample
