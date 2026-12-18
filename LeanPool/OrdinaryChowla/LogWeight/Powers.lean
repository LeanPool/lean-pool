/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the uniform power savings over the hyperbola -/

@[expose] public noncomputable section
open Finset Filter
namespace Chowla.LogWeight

private theorem fourth (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem third (x : ℝ) (hx : 0 ≤ x) :
    (x ^ (1 / 4 : ℝ)) ^ 3 = x ^ (3 / 4 : ℝ) := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

private theorem diff_bound (i : ℕ) :
    (((i + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ))⁻¹ ≤
      4 * ((((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) - (i : ℝ) ^ (1 / 4 : ℝ)) := by
  let a := ((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  let b := (i : ℝ) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have h : b ≤ a := Real.rpow_le_rpow (by positivity) (by simp) (by norm_num)
  rw [← third _ (by positivity)]
  change (a ^ 3)⁻¹ ≤ 4 * (a - b)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have he : a ^ 4 - b ^ 4 = 1 := by
    unfold a b
    rw [fourth _ (by positivity), fourth _ (by positivity)]
    simp
  calc
    _ = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by rw [← he]; ring
    _ ≤ (a - b) * (4 * a ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
      linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg a),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h 2) ha.le,
        pow_le_pow_left₀ hb h 3]
    _ = _ := by ring

theorem hyperbola (x : ℕ) :
    (∑ m ∈ Icc 1 x, ((x : ℝ) / m) ^ (3 / 4 : ℝ)) ≤ 4 * (x : ℝ) := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]
  calc
    _ ≤ ∑ i ∈ range x, (4 * (x : ℝ) ^ (3 / 4 : ℝ)) *
        ((((i + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) - (i : ℝ) ^ (1 / 4 : ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left (diff_bound i) (by positivity : 0 ≤
        (x : ℝ) ^ (3 / 4 : ℝ))).trans_eq
        (by ring)
    _ = _ := by
      rw [← mul_sum, sum_range_sub (fun i : ℕ => (i : ℝ) ^ (1 / 4 : ℝ)),
        Nat.cast_zero, Real.zero_rpow (by norm_num), sub_zero, ← third _ (by positivity),
        mul_assoc, ← pow_succ, fourth _ (by positivity)]

theorem log_deficit (x : ℕ) :
    (∑ i ∈ Icc 1 x, (Real.log x - Real.log i)) ≤ 8 * (x : ℝ) := by
  calc
    _ ≤ ∑ i ∈ Icc 1 x, 2 * ((x : ℝ) / i) ^ (3 / 4 : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hi₀ := (mem_Icc.mp hi).1
      have hx := hi₀.trans (mem_Icc.mp hi).2
      rw [← Real.log_div (by positivity) (by positivity)]
      have h := Real.log_le_rpow_div (x := (x : ℝ) / i) (by positivity) (by norm_num :
        (0 : ℝ) < 3 / 4)
      linarith only [h, show 0 ≤ ((x : ℝ) / i) ^ (3 / 4 : ℝ) by positivity]
    _ ≤ _ := by rw [← mul_sum]; linarith only [hyperbola x]

end Chowla.LogWeight
