/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

public import LeanPool.ElboimSly.Foundations.ProbabilityImports

/-!
# Lemma 7.8: the final sum of exponentials

ES22 Lemma 7.8, the displayed estimate
`4A_n e^{-c n³} + e^{-c_bm n³} + e^{-n³} + 2e^{-c n³} + e^{-n³/17} ≤ e^{-c_pp n³}`.
With `m = min(c/2, c_bm)` and `c_pp = m/2`, and (T11) in the form
`e^{-n³} + (n³ + 1) A e^{-c n³} ≤ e^{-(c/2) n³}`, the sum of the five terms (counted with
multiplicity as in `step78_bad` and `step78_H1`) is at most `e^{-(m/2) n³}` once `n ≥ 2/m`.
-/

@[expose] public section

namespace ElboimSly.Paper.Step

theorem step78_arith {A c c' cBm : ℝ} {n : ℕ} (hA0 : 0 ≤ A) (hc : 0 < c) (hc17 : c ≤ 1 / 17)
    (hcc' : c ≤ c') (hcBm : 0 < cBm) (hn : 2 / min (c / 2) cBm ≤ (n : ℝ))
    (ht11 : Real.exp (-(n : ℝ) ^ 3) + ((n : ℝ) ^ 3 + 1) * A * Real.exp (-(c * (n : ℝ) ^ 3)) ≤
      Real.exp (-(c / 2 * (n : ℝ) ^ 3))) :
    (A * Real.exp (-(c * (n : ℝ) ^ 3)) + Real.exp (-(cBm * (n : ℝ) ^ 3)) + Real.exp (-(n : ℝ) ^
      3)) +
      2 * (A * Real.exp (-(c * (n : ℝ) ^ 3))) + 2 * Real.exp (-(c' * (n : ℝ) ^ 3)) +
      Real.exp (-((n : ℝ) ^ 3 / 17)) ≤ Real.exp (-(min (c / 2) cBm / 2 * (n : ℝ) ^ 3)) := by
  set m : ℝ := min (c / 2) cBm
  set x : ℝ := (n : ℝ) ^ 3 with hx
  have hm0 : 0 < m := lt_min (by linarith only [hc]) hcBm
  have hm1 : m ≤ c / 2 := min_le_left _ _
  have hm2 : m ≤ cBm := min_le_right _ _
  have hx0 : 0 ≤ x := by positivity
  have hmn : 2 ≤ m * n := by
    rw [div_le_iff₀ hm0] at hn
    linarith only [hn]
  have hn34 : (34 : ℝ) ≤ n := by
    have hm34 : m ≤ 1 / 34 := by linarith only [hm1, hc17]
    have h : 34 ≤ 2 / m := by
      rw [le_div_iff₀ hm0]
      linarith only [hm34]
    exact h.trans hn
  have ha : A * Real.exp (-(c * x)) ≤ Real.exp (-(c / 2 * x)) := by
    have hanonneg : 0 ≤ A * Real.exp (-(c * x)) := by positivity
    have hmul : A * Real.exp (-(c * x)) ≤ (x + 1) * A * Real.exp (-(c * x)) := by
      nlinarith only [mul_nonneg hx0 hanonneg]
    have ht : Real.exp (-x) + (x + 1) * A * Real.exp (-(c * x)) ≤
        Real.exp (-(c / 2 * x)) := by
      exact ht11
    exact hmul.trans (le_of_add_le_of_nonneg_right ht (Real.exp_pos _).le)
  have key (y : ℝ) (hy : m * x ≤ y) : Real.exp (-y) ≤ Real.exp (-(m * x)) :=
    Real.exp_le_exp.2 (neg_le_neg hy)
  have e1 := ha.trans (key _ (mul_le_mul_of_nonneg_right hm1 hx0))
  have e2 := key _ (mul_le_mul_of_nonneg_right hm2 hx0)
  have e3 : Real.exp (-x) ≤ Real.exp (-(m * x)) := key _ (by
    nlinarith only [mul_le_mul_of_nonneg_right (show m ≤ 1 by linarith only [hm1, hc17]) hx0])
  have e4 := key _ (mul_le_mul_of_nonneg_right
    (show m ≤ c' by linarith only [hc, hm1, hcc']) hx0)
  have e5 : Real.exp (-(x / 17)) ≤ Real.exp (-(m * x)) := key _ (by
    nlinarith only [mul_le_mul_of_nonneg_right (show m ≤ 1 / 17 by linarith only [hm1, hc17]) hx0])
  have hsum : (A * Real.exp (-(c * x)) + Real.exp (-(cBm * x)) + Real.exp (-x)) +
      2 * (A * Real.exp (-(c * x))) + 2 * Real.exp (-(c' * x)) + Real.exp (-(x / 17)) ≤
      8 * Real.exp (-(m * x)) := by linarith only [e1, e2, e3, e4, e5]
  refine hsum.trans ?_
  have h3 : (3 : ℝ) ≤ m / 2 * x := by
    have hn2 : (3 : ℝ) ≤ (n : ℝ) ^ 2 :=
      (by norm_num : (3 : ℝ) ≤ 34 ^ 2).trans (pow_le_pow_left₀ (by norm_num) hn34 2)
    calc
      (3 : ℝ) = 1 * 3 := by norm_num
      _ ≤ (m * n / 2) * (n : ℝ) ^ 2 :=
        mul_le_mul (by linarith only [hmn]) hn2 (by norm_num) (by positivity)
      _ = m / 2 * x := by rw [hx]; ring
  have h8 : (8 : ℝ) ≤ Real.exp (m / 2 * x) := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
    have h83 : (8 : ℝ) ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
      calc
        (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    exact h83.trans (Real.exp_le_exp.2 h3)
  have hprod : Real.exp (-(m / 2 * x)) * Real.exp (m / 2 * x) = 1 := by
    rw [← Real.exp_add]
    simp
  have e : Real.exp (-(m * x)) = Real.exp (-(m / 2 * x)) * Real.exp (-(m / 2 * x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [e]
  have h := mul_le_mul_of_nonneg_left h8 (Real.exp_pos (-(m / 2 * x))).le
  rw [hprod] at h
  calc
    _ = Real.exp (-(m / 2 * x)) * (Real.exp (-(m / 2 * x)) * 8) := by ring
    _ ≤ Real.exp (-(m / 2 * x)) * 1 :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := mul_one _

end ElboimSly.Paper.Step

end
