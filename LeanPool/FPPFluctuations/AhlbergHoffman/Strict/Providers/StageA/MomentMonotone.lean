/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Lowering a nonnegative moment exponent

The exponent normalization `p' = min p 2` in the reduction of strict convexity to the contraction
property uses only the pointwise bound `t ^ p' ≤ 1 + t ^ p` and finiteness of the underlying
measure.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Providers.StageA

/-- A finite larger moment on a probability space supplies every nonnegative smaller moment. -/
theorem lintegral_rpow_lt_top_of_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hq : ∫⁻ t, (t : ℝ≥0∞) ^ q ∂F < ∞) :
    ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞ := by
  have hpoint (t : ℝ≥0) : (t : ℝ≥0∞) ^ p ≤ 1 + (t : ℝ≥0∞) ^ q := by
    by_cases ht : (t : ℝ≥0∞) ≤ 1
    · exact (ENNReal.rpow_le_one ht hp).trans le_self_add
    · exact (ENNReal.rpow_le_rpow_of_exponent_le (le_of_not_ge ht) hpq).trans le_add_self
  calc
    ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F ≤ ∫⁻ t, 1 + (t : ℝ≥0∞) ^ q ∂F :=
      lintegral_mono hpoint
    _ = 1 + ∫⁻ t, (t : ℝ≥0∞) ^ q ∂F := by
      rw [lintegral_add_left measurable_const]
      simp only [lintegral_const, measure_univ, mul_one]
    _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hq⟩

end AhlbergHoffman.Strict.Providers.StageA
