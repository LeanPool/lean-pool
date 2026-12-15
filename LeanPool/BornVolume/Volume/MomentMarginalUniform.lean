/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import Mathlib.Probability.Distributions.Exponential

/-!
# The exponential law with rate one half

The squared norm of a pair of independent standard Gaussian coordinates has this law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace BornVolume

/-- The exponential law with rate one half, equivalently chi-squared with two degrees of freedom. -/
noncomputable def expHalf : Measure ℝ := expMeasure (1 / 2)

/-- The rate-one-half exponential law is a probability measure. -/
instance instProbExpHalf : IsProbabilityMeasure expHalf :=
  isProbabilityMeasure_expMeasure (by norm_num)

end BornVolume
