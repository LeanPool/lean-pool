/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Eventually linear bound -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- A linear absolute-value bound valid for all coordinates beyond a common positive time. -/
def EventuallyLinearBound
    {ι : Type*} (w : ι → C(ℝ≥0, ℝ)) (a : ℝ) : Prop :=
  ∃ R : ℝ≥0, ∀ i, ∀ u : ℝ≥0,
    R ≤ u → |w i u| ≤ a * (u : ℝ)

end PathLaws

end
