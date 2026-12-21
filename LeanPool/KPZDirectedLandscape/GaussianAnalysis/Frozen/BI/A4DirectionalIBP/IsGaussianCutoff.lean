/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Is gaussian cutoff -/

@[expose] public section

open scoped ContDiff

namespace GaussianAnalysis

/-- A smooth cutoff that equals one on the interval of radius `n`, with controlled derivative. -/
def IsGaussianCutoff (C : ℝ) (n : ℕ) (χ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧
  (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
  (∀ x, |x| ≤ (n : ℝ) → χ x = 1) ∧
  (∀ x, 2 * (n : ℝ) ≤ |x| → χ x = 0) ∧
  (∀ x, |deriv χ x| ≤ C / (n : ℝ)) ∧
  (∀ x, |x| ≤ (n : ℝ) ∨ 2 * (n : ℝ) ≤ |x| → deriv χ x = 0)

end GaussianAnalysis

end
