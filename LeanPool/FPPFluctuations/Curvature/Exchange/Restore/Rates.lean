/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! Error rates for trimming in the old field and correcting endpoints in the original sample. -/

public section

namespace FPPCurvature

/-- Linear errors and short-segment errors at scales at most a constant times `δ` fit the
common power rate. -/
theorem restore_short_error_rate {δ x K : ℝ} (hδ : 0 ≤ δ) (hx : 0 ≤ x)
    (hK : 0 ≤ K) (h : x ≤ K * δ) :
    x ^ (1 / 20 : ℝ) ≤ K ^ (1 / 20 : ℝ) * δ ^ (1 / 20 : ℝ) :=
  (Real.rpow_le_rpow hx h (by norm_num)).trans_eq (Real.mul_rpow hK hδ)

/-- Taking a second power for the continuity of the cut minimum changes the rate from
`δ ^ (1 / 20)` to `δ ^ (1 / 400)`. The additional layer-length error fits that same rate. -/
theorem restore_endpoint_error_rate {δ x q K : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hx : 0 ≤ x)
    (hq : 0 ≤ q) (hqδ : q ≤ δ) (hK : 0 ≤ K)
    (h : x ≤ K * δ ^ (1 / 20 : ℝ)) :
    (x + q) ^ (1 / 20 : ℝ) ≤ (K + 1) ^ (1 / 20 : ℝ) * δ ^ (1 / 400 : ℝ) := by
  have hδp : δ ≤ δ ^ (1 / 20 : ℝ) := by
    conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (by norm_num) (by norm_num)
  have he : x + q ≤ (K + 1) * δ ^ (1 / 20 : ℝ) := by
    rw [add_mul, one_mul]
    exact add_le_add h (hqδ.trans hδp)
  calc
    _ ≤ ((K + 1) * δ ^ (1 / 20 : ℝ)) ^ (1 / 20 : ℝ) :=
      Real.rpow_le_rpow (add_nonneg hx hq) he (by norm_num)
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hδ _), ← Real.rpow_mul hδ]
      norm_num

end FPPCurvature
