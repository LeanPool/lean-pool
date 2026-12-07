/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Tilted Weights
-/

@[expose] public section

namespace Agafonov

/-- A strictly positive two-outcome tilt has positive log return at its own biased frequency. -/
theorem binary_tilt_log_growth_pos (p q : ℝ) (hp : 0 < p) (hp1 : p < 1)
    (hq : 0 < q) (hq1 : q < 1) (hne : p ≠ q) :
    0 < q * Real.log (q / p) + (1 - q) * Real.log ((1 - q) / (1 - p)) := by
  have hpq : p / q ≠ 1 := by
    intro h
    apply hne
    exact (div_eq_one_iff_eq (ne_of_gt hq)).mp h
  have h₁ := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (div_pos hp hq) hpq) hq
  have h₂ := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - p)
      (by linarith : 0 < 1 - q))) (by linarith : 0 ≤ 1 - q)
  have hprod₁ : q * (p / q - 1) = p - q := by
    field_simp
  have hprod₂ : (1 - q) * ((1 - p) / (1 - q) - 1) = q - p := by
    field_simp [show 1 - q ≠ 0 by linarith]
    ring
  rw [hprod₁, Real.log_div (ne_of_gt hp) (ne_of_gt hq)] at h₁
  rw [hprod₂, Real.log_div (by linarith : 1 - p ≠ 0) (by linarith : 1 - q ≠ 0)] at h₂
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt hp),
    Real.log_div (by linarith : 1 - q ≠ 0) (by linarith : 1 - p ≠ 0)]
  nlinarith

/-- Frequencies above an upward tilt retain its positive log gain. -/
theorem binary_tilt_log_growth_pos_of_ge (p q f : ℝ) (hp : 0 < p)
    (hpq : p < q) (hq1 : q < 1) (hf : q ≤ f) :
    0 < f * Real.log (q / p) + (1 - f) * Real.log ((1 - q) / (1 - p)) := by
  have hq : 0 < q := lt_trans hp hpq
  have hp1 : p < 1 := lt_trans hpq hq1
  have hg := binary_tilt_log_growth_pos p q hp hp1 hq hq1 (ne_of_lt hpq)
  have hr : (1 - q) / (1 - p) < q / p := by
    apply (div_lt_div_iff₀ (by linarith : 0 < 1 - p) hp).mpr
    nlinarith
  have hl := Real.log_lt_log (div_pos (by linarith : 0 < 1 - q)
    (by linarith : 0 < 1 - p)) hr
  have hm := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr (le_of_lt hl))
  nlinarith

/-- Frequencies below a downward tilt retain its positive log gain. -/
theorem binary_tilt_log_growth_pos_of_le (p q f : ℝ) (hq : 0 < q)
    (hqp : q < p) (hp1 : p < 1) (hf : f ≤ q) :
    0 < f * Real.log (q / p) + (1 - f) * Real.log ((1 - q) / (1 - p)) := by
  have hp : 0 < p := lt_trans hq hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  have hg := binary_tilt_log_growth_pos p q hp hp1 hq hq1 (ne_of_gt hqp)
  have hr : q / p < (1 - q) / (1 - p) := by
    apply (div_lt_div_iff₀ hp (by linarith : 0 < 1 - p)).mpr
    nlinarith
  have hl := Real.log_lt_log (div_pos hq hp) hr
  have hm := mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr (le_of_lt hl))
  nlinarith

end Agafonov
