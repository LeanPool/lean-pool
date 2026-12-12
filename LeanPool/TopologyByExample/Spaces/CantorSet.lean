/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.Metrizable.Basic

/-!
# The Cantor set

The Cantor set is the countable power `ℕ → Bool` of the two-point discrete space. Its row of
properties follows from the transfer theorems of the countable power; this file proves the results
about it shown on its page:

* `TopologyByExample.CantorSet.nonempty_homeomorph_cantorSet`: it is homeomorphic to Cantor's
  middle-thirds set in `[0, 1]`;
* `TopologyByExample.CantorSet.nonempty_homeomorph_pi`: it is homeomorphic to its own countable
  power;
* `TopologyByExample.CantorSet.exists_retraction`: every nonempty closed subset is a retract;
* `TopologyByExample.CantorSet.exists_continuous_surjective_of_compactSpace`: every nonempty
  compact metrizable space is a continuous image of it (the Hausdorff–Alexandroff theorem).

All four are short consequences of Mathlib's theory of the Cantor set.

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Topology TopologicalSpace

namespace TopologyByExample

namespace CantorSet

/-- The countable power of the two-point discrete space is homeomorphic to Cantor's middle-thirds
set `cantorSet ⊆ ℝ`. -/
theorem nonempty_homeomorph_cantorSet : Nonempty ((ℕ → Bool) ≃ₜ _root_.cantorSet) :=
  ⟨cantorSetHomeomorphNatToBool.symm⟩

/-- The Cantor set is homeomorphic to its own countable power. -/
theorem nonempty_homeomorph_pi : Nonempty ((ℕ → Bool) ≃ₜ (ℕ → ℕ → Bool)) :=
  ⟨cantorSpaceHomeomorphNatToCantorSpace⟩

attribute [local instance] PiNat.metricSpace in
/-- Every nonempty closed subset of the Cantor set is a retract of it: there is a continuous map
of the Cantor set onto the subset that fixes each of its points. -/
theorem exists_retraction {s : Set (ℕ → Bool)} (hs : IsClosed s) (hne : s.Nonempty) :
    ∃ f : (ℕ → Bool) → (ℕ → Bool), Continuous f ∧ (∀ x ∈ s, f x = x) ∧ Set.range f = s := by
  obtain ⟨f, fs, frange, hf⟩ := PiNat.exists_lipschitz_retraction_of_isClosed hs hne
  exact ⟨f, hf.continuous, fs, frange⟩

/-- **The Hausdorff–Alexandroff theorem**: every nonempty compact metrizable space is a continuous
image of the Cantor set. -/
theorem exists_continuous_surjective_of_compactSpace (X : Type*) [TopologicalSpace X]
    [MetrizableSpace X] [CompactSpace X] [Nonempty X] :
    ∃ f : (ℕ → Bool) → X, Continuous f ∧ Function.Surjective f := by
  let := metrizableSpaceMetric X
  exact exists_nat_bool_continuous_surjective_of_compact X

end CantorSet

end TopologyByExample
