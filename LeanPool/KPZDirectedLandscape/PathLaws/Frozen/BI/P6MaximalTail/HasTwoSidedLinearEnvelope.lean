/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Has two sided linear envelope -/

@[expose] public section

namespace PathLaws

/-- A common affine bound in the absolute value of time for the two-sided paths. -/
def HasTwoSidedLinearEnvelope
    {ι : Type*} (w : ι → C(ℝ, ℝ)) (a : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ y : ℝ,
    |w i y| ≤ A + a * |y|

end PathLaws

end
