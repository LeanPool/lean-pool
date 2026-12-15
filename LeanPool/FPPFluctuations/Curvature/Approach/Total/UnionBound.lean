/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The union of the fine-site test failures has polynomially small probability. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace FPPCurvature

theorem measure_encounter_union_fail {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (A : Finset α) (B : α → Set Ω) (n : ℕ) (D : ℝ)
    (hn : (1 : ℝ) ≤ n) (hA : A.card ≤ 12 * n ^ 5)
    (hB : ∀ o ∈ A, P (B o) ≤ ENNReal.ofReal ((n : ℝ) ^ (-(D + 6)))) :
    P (⋃ o ∈ A, B o) ≤ ENNReal.ofReal (12 * (n : ℝ) ^ (-D)) := by
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn
  calc
    _ ≤ ∑ o ∈ A, P (B o) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _o ∈ A, ENNReal.ofReal ((n : ℝ) ^ (-(D + 6))) := Finset.sum_le_sum hB
    _ ≤ ENNReal.ofReal (12 * (n : ℝ) ^ (-D)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (12 * (n : ℝ) ^ (5 : ℕ)) * (n : ℝ) ^ (-(D + 6)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)
        _ = 12 * (n : ℝ) ^ (-D - 1) := by
          rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hn₀]
          congr 2
          push_cast
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn (by linarith)) (by norm_num)

end FPPCurvature
