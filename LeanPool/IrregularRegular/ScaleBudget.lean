/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Growth
import Mathlib.Tactic

/-! Explicit constants for the supply-to-demand comparison in Section 6. -/

public section

namespace IrregularRegular

/-- The paper's growth range makes both the union-bound budget and the greedy
selection budget valid with the stated mean lower bound. -/
theorem uniform_scale_budget (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → 2 ≤ d →
      (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 12 - ε) →
      let m := c * (n : ℝ) / (d : ℝ) ^ 3
      let B := 16 * (d : ℝ) ^ 2 * Real.sqrt (n : ℝ)
      0 < m ∧ 0 < B ∧ 6 * (d : ℝ) * B < m / 2 ∧
      (2 * (d : ℝ) * ((d : ℝ) * Real.sqrt (n : ℝ) +
        (d : ℝ) * ((d : ℝ) + 1))) / B +
        (4 * (d : ℝ)) * (4 * ((2 * d * (d + 1) ^ 2 : ℕ) : ℝ) / m) < 1 := by
  obtain ⟨N, hN⟩ := eventually_pow_six_lt_sqrt ε (max 2 (512 / c)) hε
    (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  refine ⟨max 1 N, ?_⟩
  intro n d hn hd hr
  let D := (d : ℝ)
  let S := Real.sqrt (n : ℝ)
  have hd2 : 2 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hn))
  have hs : 0 < S := Real.sqrt_pos.2 hn0
  have hd0 : 0 < D := by linarith
  have hSq : S ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
  have h0 := hN n ((le_max_right 1 N).trans hn) d hr
  change max (2 : ℝ) (512 / c) * D ^ 6 < S at h0
  have h1 : 2 * D ^ 6 < S := (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)).trans_lt
    h0
  have h2 : (512 / c) * D ^ 6 < S := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by
    positivity)).trans_lt h0
  have h2' : 512 * D ^ 6 < c * S := by
    rw [div_mul_eq_mul_div] at h2
    have h := (div_lt_iff₀ hc).1 h2
    simpa only [mul_comm S c] using h
  have hd1 : 1 ≤ D := hd2.trans' (by norm_num)
  have hD6 : D ≤ D ^ 6 := by
    simpa using (pow_le_pow_right₀ hd1 (show 1 ≤ (6 : ℕ) by decide))
  have hD1 : D + 1 ≤ S := by linarith only [h1, hD6, hd1]
  change 0 < c * (n : ℝ) / D ^ 3 ∧ 0 < 16 * D ^ 2 * S ∧
    6 * D * (16 * D ^ 2 * S) < (c * (n : ℝ) / D ^ 3) / 2 ∧ _
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    apply (lt_div_iff₀ (pow_pos hd0 3)).2
    rw [← hSq]
    have hh := mul_lt_mul_of_pos_right h2' hs
    have hK : (0 : ℝ) ≤ D ^ 6 * S := by positivity
    nlinarith only [hh, hK]
  · let B := 16 * D ^ 2 * S
    let m := c * (n : ℝ) / D ^ 3
    have hBp : 0 < B := by dsimp [B]; positivity
    have hmp : 0 < m := by dsimp [m]; positivity
    have hdisc : (2 * D * (D * S + D * (D + 1))) / B ≤ 1 / 4 := by
      apply (div_le_iff₀ hBp).2
      dsimp [B]
      have hh := mul_le_mul_of_nonneg_left hD1 (show (0 : ℝ) ≤ 2 * D ^ 2 by positivity)
      nlinarith only [hh]
    have hpow : D ^ 7 ≤ D ^ 6 * S := by
      rw [show (7 : ℕ) = 6 + 1 by decide, pow_add, pow_one]
      exact mul_le_mul_of_nonneg_left (by linarith only [hD1]) (by positivity)
    have hsize : (D + 1) ^ 2 ≤ 4 * D ^ 2 := by
      nlinarith only [hd1, mul_nonneg (show (0 : ℝ) ≤ D - 1 by linarith only [hd1])
        (show (0 : ℝ) ≤ 3 * D + 1 by positivity)]
    have hdep : (4 * D) * (4 * (2 * D * (D + 1) ^ 2) / m) < 1 / 2 := by
      simp only [← mul_div_assoc]
      apply (div_lt_iff₀ hmp).2
      dsimp [m]
      simp only [← mul_div_assoc]
      apply (lt_div_iff₀ (pow_pos hd0 3)).2
      rw [← hSq]
      have hMul := mul_le_mul_of_nonneg_left hsize (show (0 : ℝ) ≤ 32 * D ^ 5 by positivity)
      have hcmp : 128 * D ^ 7 ≤ 128 * D ^ 6 * S := by nlinarith only [hpow]
      have hGood := mul_lt_mul_of_pos_right h2' hs
      have hnon : 0 ≤ D ^ 6 * S := by positivity
      nlinarith only [hMul, hcmp, hGood, hnon]
    push_cast
    change (2 * D * (D * S + D * (D + 1))) / B + (4 * D) * (4 * (2 * D * (D + 1) ^ 2) / m) < 1
    linarith only [hdisc, hdep]

end IrregularRegular
