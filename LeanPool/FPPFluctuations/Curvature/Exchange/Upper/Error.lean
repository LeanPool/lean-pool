/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! The two endpoint adjustments, witness slack, and row accuracies have a common power modulus. -/

public section

namespace FPPCurvature

private theorem upper_error_power (x y p : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) := by
  have hm : 0 ≤ max x y := hx.trans (le_max_left ..)
  calc
    _ ≤ (2 * max x y) ^ p :=
      Real.rpow_le_rpow (add_nonneg hx hy) (by linarith only [le_max_left x y, le_max_right x y]) hp
    _ = _ * (max x y) ^ p := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hy _)

/-- The endpoint motion exponent composes twice, with a separate contribution for the chosen
window height. -/
theorem upper_endpoint_rate {h b K v : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (hb₁ : b ≤ 1)
    (hK : 0 ≤ K) (hv : 0 ≤ v) (hv₁ : v ≤ b + K * h ^ (1 / 20 : ℝ)) :
    v ^ (1 / 20 : ℝ) ≤
      (2 : ℝ) ^ (1 / 20 : ℝ) *
        (b ^ (1 / 400 : ℝ) + K ^ (1 / 20 : ℝ) * h ^ (1 / 400 : ℝ)) := by
  let p : ℝ := 1 / 20
  calc
    v ^ p ≤ (b + K * h ^ p) ^ p := Real.rpow_le_rpow hv hv₁ (by positivity)
    _ ≤ (2 : ℝ) ^ p * (b ^ p + (K * h ^ p) ^ p) :=
      upper_error_power b _ p hb (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Real.mul_rpow hK (Real.rpow_nonneg hh _), ← Real.rpow_mul hh]
      have hp : p * p = 1 / 400 := by norm_num [p]
      rw [hp]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      exact add_le_add_left
        (Real.rpow_le_rpow_of_exponent_ge' hb hb₁ (by norm_num : (0 : ℝ) ≤ 1 / 400)
          (by norm_num [p] : (1 / 400 : ℝ) ≤ p)) _

end FPPCurvature
