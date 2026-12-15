/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.BicausalOT.Solution
meta import LeanPoolLinters.Challenge

/-! # Main theorem statements -/

challenge_pair

public theorem problem_exists_measurable_selection.{u_1, u_2} :
    ∀ {α : Type u_1} [ MeasurableSpace α] {Y : Type u_2} [ MetricSpace Y]
      [TopologicalSpace.SeparableSpace Y] [CompleteSpace Y] [ MeasurableSpace Y]
      [BorelSpace Y] {Φ : α → Set Y},
      (∀ (a : α), (Φ a).Nonempty) →
        (∀ (a : α), IsClosed (Φ a)) →
          (∀ (U : Set Y), IsOpen U → MeasurableSet.{u_1} (α := α) {a | (Φ a ∩ U).Nonempty}) →
            ∃ f, Measurable f ∧ ∀ (a : α), f a ∈ Φ a :=
  _root_.MeasurableSelection.exists_measurable_selection
