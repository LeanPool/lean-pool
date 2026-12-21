/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Eventually two sided linear bound -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- A linear absolute-value bound valid beyond a common radius in both time directions. -/
def EventuallyTwoSidedLinearBound
    {ι : Type*} (w : ι → C(ℝ, ℝ)) (a : ℝ) : Prop :=
  ∃ R : ℝ≥0, ∀ i, ∀ y : ℝ,
    (R : ℝ) ≤ |y| → |w i y| ≤ a * |y|

end PathLaws

end
