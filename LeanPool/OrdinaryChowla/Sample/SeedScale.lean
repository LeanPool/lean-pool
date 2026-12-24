/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Sample.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two numerical bounds needed at the start of iteration -/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample

/-- Initial density for the seed sampling step. -/
def rho₀ (Q : ℕ) : ℝ := exp (-((log (log Q)) ^ (19 / 10 : ℝ)))

/-- Upper scale allowed for the initial seed. -/
def cap₀ (Q : ℕ) : ℝ := exp (exp (log (log Q) / 4))

theorem stage_cap_eventually :
    ∀ᶠ Q : ℕ in atTop, 2 * allowance Q ≤ exp (log (log Q) / 4) := by
  have small := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 20 by norm_num)
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    log_atTop.eventually (small.bound (show (0 : ℝ) < 1 / 2 by norm_num))] with Q hL hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL _)] at hs
  have hl := (le_abs_self _).trans hs
  have e : exp (log (log Q) / 4) = (log Q) ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos hL]
    congr 1
    ring
  rw [e, show (1 / 4 : ℝ) = 1 / 5 + 1 / 20 by norm_num, Real.rpow_add hL, allowance]
  linarith only [mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hL (1 / 5)).le]

theorem stage_budget_eventually {c : ℝ} (hc : 0 < c) :
    ∀ᶠ Q : ℕ in atTop, growth (-c) Q ≤ rho₀ Q := by
  have hpow : Tendsto (fun Q : ℕ => (log (log Q)) ^ (1 / 10 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp iterLog_atTop
  filter_upwards [iterLog_atTop.eventually_gt_atTop 0,
    (hpow.const_mul_atTop hc).eventually_ge_atTop 1] with Q hu he
  rw [growth, rho₀, exp_le_exp, neg_mul, neg_le_neg_iff]
  have e : log (log Q) ^ 2 = (log (log Q)) ^ (19 / 10 : ℝ) * log (log Q) ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_add hu]
    norm_num
  rw [e]
  linarith only [mul_le_mul_of_nonneg_right he (Real.rpow_pos_of_pos hu (19 / 10)).le]

end Chowla.Sample
