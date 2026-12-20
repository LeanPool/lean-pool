/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.Base101

/-! Kernel-checked starting interval for the base-1019 angle recurrence. -/

@[expose] public section

namespace Twist

private theorem seed1019_sin :
    0.0003853769106744310663 ≤ Real.sin (Real.pi / 8152) ∧
    Real.sin (Real.pi / 8152) ≤ 0.0003853769106767286533 := by
  have h1 : 0.00038537692021464588302 ≤ Real.pi / 8152 := by linarith [Real.pi_gt_d20]
  have h2 : Real.pi / 8152 ≤ 0.00038537692021464588304 := by linarith [Real.pi_lt_d20]
  have hp : 0 ≤ Real.pi / 8152 := by positivity
  have h := Real.sin_bound (x := Real.pi / 8152) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_of_nonneg hp, abs_le] at h
  have h5 := pow_le_pow_left₀ hp h2 5
  have hlo := pow_le_pow_left₀ (by norm_num) h1 3
  have hhi := pow_le_pow_left₀ hp h2 3
  constructor <;> linarith only [h.1, h.2, h1, h2, h5, hlo, hhi]

private theorem seed1019_half :
    0.9999997029692734345214 ≤ Real.cos (2 * (Real.pi / 8152)) ∧
    Real.cos (2 * (Real.pi / 8152)) ≤ 0.9999997029692734380632 := by
  rw [Real.cos_two_mul]
  have h := Real.sin_sq_add_cos_sq (Real.pi / 8152)
  have hl := pow_le_pow_left₀ (by norm_num) seed1019_sin.1 2
  have hu := pow_le_pow_left₀ ((by norm_num : (0 : ℝ) ≤ 0.0003853769106744310663).trans
    seed1019_sin.1) seed1019_sin.2 2
  constructor <;> linarith only [h, hl, hu]

private theorem seed1019_double {x l h : ℝ} (a b : ℝ) (hx : l ≤ Real.cos x ∧ Real.cos x ≤ h)
    (hl : 0 ≤ l) (ha : a ≤ 2 * l * l - 1) (hb : 2 * h * h - 1 ≤ b) :
    a ≤ Real.cos (2 * x) ∧ Real.cos (2 * x) ≤ b := by
  rw [Real.cos_two_mul]
  constructor <;> nlinarith

theorem seed1019 :
    999980990092788 / 1000000000000000 ≤ Real.cos (2 * Real.pi / 1019) ∧
    Real.cos (2 * Real.pi / 1019) ≤ 999980990092789 / 1000000000000000 := by
  have h1 := seed1019_double 0.9999988118772701925906 0.9999988118772702067579
    seed1019_half (by norm_num) (by norm_num) (by norm_num)
  have h2 := seed1019_double 0.9999952475119040416045 0.9999952475119040982738
    h1 (by norm_num) (by norm_num) (by norm_num)
  have h3 := seed1019_double (999980990092788 / 1000000000000000)
    (999980990092789 / 1000000000000000) h2 (by norm_num) (by norm_num) (by norm_num)
  rw [show 2 * Real.pi / 1019 = 2 * (2 * (2 * (2 * (Real.pi / 8152)))) by ring]
  exact h3

end Twist
