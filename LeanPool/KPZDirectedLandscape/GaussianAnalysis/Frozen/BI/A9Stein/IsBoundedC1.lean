/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Is bounded C1 -/

@[expose] public section



namespace GaussianAnalysis

/-- Continuous differentiability with uniform bounds on the function and its derivative. -/
def isBoundedC1 (F : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 F ∧
    ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C ∧ ‖deriv F x‖ ≤ C

end GaussianAnalysis

end
