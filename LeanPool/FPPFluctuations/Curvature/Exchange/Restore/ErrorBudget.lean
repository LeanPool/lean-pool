/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common rates for the trim, crossing, continuity and priced comparison errors. -/

public section

namespace FPPCurvature

/-- All short rates used in restoration fit the scale of the final error. -/
theorem restore_rate_schedule {δ βo : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hβo : 0 ≤ βo) :
    let β := min βo (1 / 400)
    δ ≤ δ ^ (1 / 20 : ℝ) ∧
    δ ^ (1 / 20 : ℝ) ≤ δ ^ (1 / 400 : ℝ) ∧
    δ ^ (1 / 400 : ℝ) ≤ δ ^ β ∧ δ ^ βo ≤ δ ^ β := by
  intro β
  constructor
  · conv_lhs => rw [← Real.rpow_one δ]
    exact Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (by norm_num) (by norm_num)
  exact ⟨Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (by norm_num) (by norm_num),
    Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (le_min hβo (by norm_num)) (min_le_right ..),
    Real.rpow_le_rpow_of_exponent_ge' hδ hδ₁ (le_min hβo (by norm_num)) (min_le_left ..)⟩

/-- A common allowance covers the old discarded pieces, the new crossing, three corrections,
and the two row joins. The exterior bound has its own exponent. -/
theorem restore_sum_error_budget {Q δ βo Co A A' Cr M : ℝ}
    (hQ : 0 ≤ Q) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hβo : 0 ≤ βo) (hCo : 0 ≤ Co)
    (hA : 0 ≤ A) (hCr : 0 ≤ Cr) (hM : 1 ≤ M)
    (hAM : A ≤ M) (hA'M : A' ≤ M) (hCrM : Cr ≤ M) :
    let v := δ ^ (1 / 20 : ℝ)
    let w := δ ^ (1 / 400 : ℝ)
    let β := min βo (1 / 400)
    2 * (Co * δ ^ βo * Q) + 4 * (v * Q) + 4 * (A * v * Q) +
      (5 * (2 * A * v * Q) + 2 * Cr * v * Q +
        3 * ((A' * (M + 1) ^ (1 / 20 : ℝ) + 1) * w * Q)) ≤
      (2 * Co + 100 * M ^ (4 : ℕ)) * δ ^ β * Q := by
  intro v w β
  obtain ⟨_, hvw, hwβ, hoβ⟩ := restore_rate_schedule hδ hδ₁ hβo
  have hw : 0 ≤ w := Real.rpow_nonneg hδ _
  have hm : 0 ≤ M := zero_le_one.trans hM
  have hpow : (M + 1) ^ (1 / 20 : ℝ) ≤ M + 1 := by
    conv_rhs => rw [← Real.rpow_one (M + 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hM]) (by norm_num)
  have hc : A' * (M + 1) ^ (1 / 20 : ℝ) + 1 ≤ M * (M + 1) + 1 :=
    add_le_add_left (mul_le_mul hA'M hpow (Real.rpow_nonneg (by positivity) _) hm) _
  have hcoef : 4 + 14 * A + 2 * Cr + 3 * (A' * (M + 1) ^ (1 / 20 : ℝ) + 1) ≤ 100 * M ^ (4 : ℕ) := by
    have hm₂ : M ≤ M ^ (2 : ℕ) := by nlinarith only [mul_nonneg hm (sub_nonneg.mpr hM)]
    have hm₄ : M ^ (2 : ℕ) ≤ M ^ (4 : ℕ) :=
      pow_le_pow_right₀ hM (by norm_num)
    nlinarith only [hc, hAM, hCrM, hM, hm₂, hm₄]
  calc
    _ ≤ 2 * (Co * δ ^ β * Q) + 4 * (w * Q) + 4 * (A * w * Q) +
        (5 * (2 * A * w * Q) + 2 * Cr * w * Q +
          3 * ((A' * (M + 1) ^ (1 / 20 : ℝ) + 1) * w * Q)) := by
      have hh := mul_le_mul_of_nonneg_right hvw hQ
      have ha := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvw hA) hQ
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvw hCr) hQ
      have ho := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hoβ hCo) hQ
      linarith only [hh, ha, hb, ho]
    _ = 2 * (Co * δ ^ β * Q) +
        (4 + 14 * A + 2 * Cr + 3 * (A' * (M + 1) ^ (1 / 20 : ℝ) + 1)) * w * Q := by ring
    _ ≤ 2 * (Co * δ ^ β * Q) + 100 * M ^ (4 : ℕ) * δ ^ β * Q :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hcoef hwβ hw (by positivity)) hQ) _
    _ = _ := by ring

end FPPCurvature
