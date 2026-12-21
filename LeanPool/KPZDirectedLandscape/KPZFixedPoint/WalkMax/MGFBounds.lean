/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.WalkMax.GeometricMgf
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Quadratic control of the geometric exponential moment on a symmetric interval. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

theorem geometricStep_mgf_le :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, |a| ≤ Real.log 2 / 2 →
      (∫ j, Real.exp (a * centeredStep j) ∂geometricStep) ≤ Real.exp (C * a ^ 2) := by
  refine ⟨8, by norm_num, ?_⟩
  intro a ha
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : Real.log 2 < 7 / 10 := Real.log_two_lt_d9.trans (by norm_num)
  have hdom : -Real.log 2 < a := by linarith [(abs_le.mp ha).1]
  rw [(geometricStep_mgf a hdom).2]
  let x := (Real.exp (-a) - 1) ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hab : |Real.exp (-a) - 1| ≤ 2 * |a| := by
    simpa only [abs_neg] using
      (Real.abs_exp_sub_one_le (x := -a) (by rw [abs_neg]; linarith))
  have hxs : x ≤ 4 * a ^ 2 := by
    calc
      x = |Real.exp (-a) - 1| ^ 2 := by rw [sq_abs]
      _ ≤ (2 * |a|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab _
      _ = 4 * a ^ 2 := by rw [mul_pow, sq_abs]; norm_num
  have hx : x ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (show |a| ≤ 7 / 20 by linarith) 2
    rw [sq_abs] at h
    linarith
  have hx' : 0 < 1 - x := by linarith
  have hex : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hid : Real.exp a * (1 - x) = 2 - Real.exp (-a) := by
    dsimp only [x]
    calc
      _ = Real.exp a * Real.exp (-a) * (2 - Real.exp (-a)) := by ring
      _ = _ := by rw [hex, one_mul]
  rw [← hid, div_mul_eq_div_div, div_self (Real.exp_ne_zero _)]
  calc
    1 / (1 - x) ≤ 1 + 2 * x := by
      apply (div_le_iff₀ hx').2
      nlinarith [mul_nonneg hx0 (show 0 ≤ 1 - 2 * x by linarith)]
    _ ≤ 1 + 8 * a ^ 2 := by linarith
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp (8 * a ^ 2)

end KPZDirectedLandscape.KPZFixedPoint
