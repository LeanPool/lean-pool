/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtGap

/-! # Sqrt Uniform -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Real Filter

/-- A smaller explicit coefficient permits the same additive constant at every order. -/
def uniformCoeff : ℝ := coeff / exp ((2 : ℝ) ^ 19)

theorem uniformCoeff_pos : 0 < uniformCoeff := div_pos coeff_pos (exp_pos _)

theorem uniformCoeff_le : uniformCoeff ≤ coeff :=
  div_le_self coeff_pos.le (Real.one_le_exp (by positivity))

theorem mass_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : MassEstimate b) :
    MassEstimate a := by
  intro n hn T hc hs hl
  refine le_trans ?_ (hb hc hs hl)
  gcongr

theorem sqrt_lower_all {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    uniformCoeff * Real.sqrt (Real.logb 2 n) - Real.logb 2 3 ≤ degreeLogGap n := by
  have hh := sqrt_lower_of_mass uniformCoeff_pos (uniformCoeff_le.trans coeff_small)
    (mass_mono uniformCoeff_pos uniformCoeff_le mass_proved) hn
  have he : uniformCoeff * Real.sqrt 2 * Real.exp ((2 : ℝ) ^ 19) = coeff * Real.sqrt 2 := by
    rw [mul_right_comm, uniformCoeff, div_mul_cancel₀ _ (exp_pos _).ne']
  have h2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hu : coeff * Real.sqrt 2 ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left h2 coeff_pos.le, coeff_small]
  have h3 : 1 ≤ Real.logb 2 3 := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) (by norm_num)
  rw [he, max_eq_left (hu.trans h3)] at hh
  exact hh

/-- The exact minimum is used here, with real logarithms. -/
theorem min_no_stable_sqrt {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    Real.logb 2 n + uniformCoeff * Real.sqrt (Real.logb 2 n) - Real.logb 2 3 ≤
      (minNoStableDegree n : ℝ) := by
  have h := sqrt_lower_all hn
  rw [degreeLogGap, dite_eq_right (NeZero.ne n)] at h
  linarith

end Twist.RootGap
