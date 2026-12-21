/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Basic

/-! # Has AEC1 scalar sections -/

@[expose] public section

open MeasureTheory

namespace GaussianAnalysis

/-- Almost every scalar section of the test function is continuously differentiable. -/
def HasAEC1ScalarSections {R : Type*} [MeasurableSpace R]
    (μ : Measure R) (q : ℝ × R → ℝ) : Prop :=
  ∀ᵐ r ∂μ, ContDiff ℝ 1 (fun b => q (b, r))

end GaussianAnalysis

end
