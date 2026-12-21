/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.LowerSupport
public import Mathlib.Data.Nat.Choose.Bounds

/-! Summing the low- and high-order bounds over support sizes.
We retain both factorial denominators in the high - order sum. -/

@[expose] public section

noncomputable section
namespace Twist.Lower

variable {R X : ℝ}

private theorem pow_div_factorial {u : ℝ} (hu : 0 ≤ u) (j : ℕ) :
    (u / j) ^ j ≤ u ^ j / j.factorial := by
  rw [div_pow]
  have h : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast j.factorial_le_pow
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) h

private theorem low_term (hR : 0 ≤ R) (hX : 400 * R ≤ X) (j : ℕ) :
    ((4 * 25 ^ (j + 1) : ℕ) : ℝ) * lowCost R (j + 1) ≤
      1600 * R * (X ^ j / j.factorial) := by
  have hfac : (j.factorial : ℝ) ≤ ↑((j + 1).factorial) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ j)
  calc
    _ = 4 * (400 * R / (↑(j + 1 : ℕ) : ℝ)) ^ (j + 1) := by
      unfold lowCost
      have he : 400 * R / (↑(j + 1 : ℕ) : ℝ) =
          (25 : ℝ) * 4 * (4 * R / (↑(j + 1 : ℕ) : ℝ)) := by ring
      rw [Nat.cast_mul, Nat.cast_pow, he, mul_pow, mul_pow]
      norm_num
      ring
    _ ≤ 4 * ((400 * R) ^ (j + 1) / ((j + 1).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (pow_div_factorial (by positivity) _) (by norm_num)
    _ ≤ 4 * ((400 * R) ^ (j + 1) / (j.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
        (by positivity) hfac) (by norm_num)
    _ = 1600 * R * ((400 * R) ^ j / (j.factorial : ℝ)) := by rw [pow_succ]; ring
    _ ≤ _ := by gcongr

private theorem high_term (hR : 0 ≤ R) (hX : 0 ≤ X)
    {d : ℕ} (h : 1600 * R * d ≤ X ^ 2) (j : ℕ) :
    ((2 * 4 ^ j * d.choose j : ℕ) : ℝ) * highCost R j ≤
      (64 * R * Real.exp X) * (X ^ j / j.factorial) := by
  calc
    _ = 64 * R * (d.choose j : ℝ) * (1600 * R / j) ^ j := by
      unfold highCost
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, pow_succ]
      have he : 1600 * R / j =
          (4 : ℝ) * 4 * 25 * (4 * R / j) := by ring
      rw [he, mul_pow, mul_pow, mul_pow]
      norm_num
      ring
    _ ≤ 64 * R * ((d : ℝ) ^ j / j.factorial) * ((1600 * R) ^ j / j.factorial) := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (Nat.choose_le_pow_div _ _) (by positivity))
        (pow_div_factorial (by positivity) _) (by positivity) (by positivity)
    _ = 64 * R * ((1600 * R * d) ^ j / ((j.factorial : ℝ) * j.factorial)) := by
      rw [mul_pow, div_mul_eq_div_div]
      ring
    _ ≤ 64 * R * ((X ^ 2) ^ j / ((j.factorial : ℝ) * j.factorial)) := by gcongr
    _ = 64 * R * (X ^ j / j.factorial) * (X ^ j / j.factorial) := by
      rw [sq, mul_pow, div_mul_eq_div_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp X hX _) (by positivity))
      (by positivity)

theorem low_series (hR : 0 ≤ R) (hX : 400 * R ≤ X) (d : ℕ) :
    (∑ j ∈ Finset.range d, ((4 * 25 ^ (j + 1) : ℕ) : ℝ) * lowCost R (j + 1)) ≤
      1600 * R * Real.exp X := by
  have hx : 0 ≤ X := by linarith
  refine le_trans (Finset.sum_le_sum (fun j _ => low_term hR hX j)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx _) (by positivity)

theorem high_series (hR : 0 ≤ R) (hX : 0 ≤ X) {d : ℕ} (h : 1600 * R * d ≤ X ^ 2) :
    (∑ j ∈ Finset.range d, ((2 * 4 ^ (j + 1) * d.choose (j + 1) : ℕ) : ℝ) * highCost R (j + 1)) ≤
      64 * R * Real.exp (2 * X) := by
  refine le_trans (Finset.sum_le_sum (fun j _ => high_term hR hX h (j + 1))) ?_
  have he := Real.sum_le_exp_of_nonneg hX (d + 1)
  rw [Finset.sum_range_succ'] at he
  have he' : (∑ j ∈ Finset.range d, X ^ (j + 1) / (↑(j + 1).factorial : ℝ)) ≤ Real.exp X := by
    norm_num at he
    linarith only [he]
  rw [← Finset.mul_sum, two_mul X, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left he' (by positivity)

end Twist.Lower
