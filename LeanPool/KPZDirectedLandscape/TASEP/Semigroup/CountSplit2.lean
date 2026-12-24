/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Probability.Distributions.Poisson.Basic
import LeanPool.KPZDirectedLandscape.TASEP.Semigroup.CountSplit

/-!
# Poisson reindexing at the TASEP attempt rate

The two independent counts have parameters proportional to their elapsed
times. Convolution adds those parameters.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem semigroup_poisson_add (N : ℕ) (s t : ℝ≥0) (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' l : ℕ, (poissonMeasure ((N : ℝ≥0) * s) {k} *
        poissonMeasure ((N : ℝ≥0) * t) {l}) * f (k + l)) =
      ∑' n : ℕ, poissonMeasure ((N : ℝ≥0) * (s + t)) {n} * f n := by
  rw [semigroup_count_convolution, poissonMeasure_conv_poissonMeasure, mul_add]

end KPZDirectedLandscape.TASEP
