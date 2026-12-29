/-
Copyright (c) 2026 Elliot Glazer and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elliot Glazer and contributors
-/
-- Modified for Lean Pool.

module

public import LeanPool.TernaryGoldbachCompletion.Budget

/-! # LowerRatio

Part of the certified ternary Goldbach development. -/

@[expose] public section

open Real
namespace GoldbachEnergy
namespace LowerDenominators
private def ratioCheck (n totient : ℕ) : Bool :=
  decide (99 * n < totient ^ 2)

private theorem checkedLowerRange : checkTotientRange id ratioCheck 2100 231 = true := by
  decide +kernel

/-- The totient ratio bound starting at the lower threshold needed by the major arcs. -/
theorem lower_phi_ratio (q : ℕ) (hq : 2100 ≤ q) : 99 * q < q.totient ^ 2 := by
  by_cases h : q < 2331
  · exact of_decide_eq_true (checkTotientRange_correct checkedLowerRange hq h)
  · have hh := phi_ratio q (by omega)
    omega

end LowerDenominators

theorem lower_principal_ratio {N : ℝ} (hn : 2 * 10 ^ 19 ≤ N) (q : ℕ)
    (hq : 1.1 * (Real.log N) ^ 2 < q) : Real.log N / (q.totient : ℝ) < 0.096 := by
  have hn0 : 0 < N := lt_of_lt_of_le (by norm_num) hn
  have hL : 44 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hn0).mpr
    calc Real.exp 44 = Real.exp 1 ^ 44 := by rw [← Real.exp_natCast_mul]; norm_num
         _ ≤ (2.7182818286 : ℝ) ^ 44 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le _
         _ ≤ 2 * 10 ^ 19 := by norm_num
         _ ≤ _ := hn
  have hqi : 2100 ≤ q := by
    by_contra! hc
    have h' : (q : ℝ) ≤ 2099 := by exact_mod_cast (show q ≤ 2099 by omega)
    nlinarith [sq_nonneg (Real.log N - 44)]
  have hφ : (99 : ℝ) * q < (q.totient : ℝ) ^ 2 := by
    exact_mod_cast LowerDenominators.lower_phi_ratio q hqi
  have hf : (0 : ℝ) < q.totient := by exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  rw [div_lt_iff₀ hf]
  by_contra! hu
  have hs := sq_le_sq' (show -(Real.log N) ≤ 0.096 * (q.totient : ℝ) by linarith) hu
  nlinarith
end GoldbachEnergy
