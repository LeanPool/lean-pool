/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb
import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.Percolation.HalfLeBondCriticalProb

/-!
# From the infimum atom to a subcritical zero atom

A positive atom at zero forces the essential lower endpoint to be zero:
every positive lower endpoint has a positive mass below it. Consequently the
zero atom is bounded by the atom at the essential infimum. Harris's lower
bound then supplies the subcriticality needed by the shape theorem.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Shape

/-- The atom at zero is no larger than the atom at the essential lower endpoint. -/
theorem measure_zero_le_measure_weightEssInf
    (F : Measure ℝ≥0) :
    F {0} ≤ F {weightEssInf F} := by
  by_cases hzero : F {0} = 0
  · rw [hzero]
    exact bot_le
  · have hset : {a : ℝ≥0 | F (Iio a) = 0} = {0} := by
      ext a
      constructor
      · intro ha
        change a = 0
        by_contra hne
        have ha0 : 0 < a := pos_iff_ne_zero.mpr hne
        have hle : F {0} ≤ F (Iio a) :=
          measure_mono (singleton_subset_iff.mpr ha0)
        rw [ha] at hle
        exact hzero (nonpos_iff_eq_zero.mp hle)
      · rintro rfl
        simp only [mem_ofPred_eq, ← bot_eq_zero, Iio_bot, measure_empty]
    have hinf : weightEssInf F = 0 := by
      rw [weightEssInf, hset, csSup_singleton]
    rw [hinf]

/-- The numerical infimum-atom hypothesis implies the subcritical zero-atom hypothesis. -/
theorem measure_zero_lt_bondCriticalProb
    (F : Measure ℝ≥0)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞)) :
    F {0} < ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
  have hhalf : (1 / 2 : ℝ≥0∞) ≤
      ENNReal.ofReal (CurvatureVariance.bondCriticalProb 1) := by
    have h := ENNReal.ofReal_le_ofReal half_le_bondCriticalProb
    simpa only [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h
  exact ((measure_zero_le_measure_weightEssInf F).trans_lt hAtom).trans_le hhalf

end AhlbergHoffman.Strict.Shape
