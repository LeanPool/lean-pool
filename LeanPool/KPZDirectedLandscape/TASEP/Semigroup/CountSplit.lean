/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Addition of two attempt counts

The expectation of a nonnegative function of the sum of two independent
counts is the expectation under their convolution.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem semigroup_count_convolution (μ ν : Measure ℕ) [SFinite ν] (f : ℕ → ℝ≥0∞) :
    (∑' k : ℕ, ∑' l : ℕ, (μ {k} * ν {l}) * f (k + l)) =
      ∑' n : ℕ, (μ ∗ ν) {n} * f n := by
  calc
    _ = ∫⁻ k, ∫⁻ l, f (k + l) ∂ν ∂μ := by
      rw [lintegral_countable']
      apply tsum_congr
      intro k
      rw [lintegral_countable', ← ENNReal.tsum_mul_right]
      exact tsum_congr fun l => by ac_rfl
    _ = ∫⁻ n, f n ∂(μ ∗ ν) := (Measure.lintegral_conv Measurable.of_discrete).symm
    _ = _ := by rw [lintegral_countable']; exact tsum_congr fun n => mul_comm _ _

end KPZDirectedLandscape.TASEP
