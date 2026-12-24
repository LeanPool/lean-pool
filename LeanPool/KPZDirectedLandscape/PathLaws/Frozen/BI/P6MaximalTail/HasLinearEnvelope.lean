/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-! # Has linear envelope -/

@[expose] public section

open scoped NNReal

namespace PathLaws

/-- A common affine bound on the absolute values of the paths at nonnegative times. -/
def HasLinearEnvelope
    {ι : Type*} (w : ι → C(ℝ≥0, ℝ)) (a : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ i, ∀ u : ℝ≥0,
    |w i u| ≤ A + a * (u : ℝ)

end PathLaws

end
