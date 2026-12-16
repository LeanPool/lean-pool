/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.BinomialVarianceLocal
import Mathlib.Tactic

/-! Finite-sum normalization and factorial moments for the binomial mass. -/

public section
open Finset
namespace IrregularRegular

/-- The atom masses sum to one on the whole support. -/
theorem sum_binMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binMass n k p = 1 := by
  calc
    _ = (p + (1 - p)) ^ n := by
      rw [add_pow]
      exact sum_congr rfl fun _ _ => by unfold binMass; ring
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

/-- Multiplying an atom by its index lowers the number of trials by one. -/
theorem binMass_mul_succ (n k : ℕ) (p : ℝ) :
    ((k : ℝ) + 1) * binMass (n + 1) (k + 1) p = (n + 1 : ℕ) * p * binMass n k p := by
  have h : ((k : ℝ) + 1) * ((n + 1).choose (k + 1) : ℝ) = ((n : ℝ) + 1) * (n.choose k : ℝ) := by
    have h' := (Nat.add_one_mul_choose_eq n k).symm
    rw [Nat.mul_comm ((n + 1).choose (k + 1))] at h'
    exact_mod_cast h'
  simp only [binMass, Nat.add_sub_add_right, pow_succ', Nat.cast_add, Nat.cast_one]
  linear_combination h * p * p ^ k * (1 - p) ^ (n - k)

/-- First moment. -/
theorem sum_mul_binMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * binMass n k p = (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ]
    simp only [← Nat.cast_succ]
    calc
      _ = ∑ k ∈ range (n + 1), (n + 1 : ℕ) * p * binMass n k p := by
        apply sum_congr rfl
        intro k hk
        simpa only [Nat.cast_succ] using binMass_mul_succ n k p
      _ = _ := by rw [← mul_sum, sum_binMass, mul_one]

/-- Second factorial moment. -/
theorem sum_factorial_two_mul_binMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * binMass n k p =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_succ, add_sub_cancel_right]
    calc
      _ = ∑ k ∈ range (n + 1), (((n : ℝ) + 1) * p) * ((k : ℝ) * binMass n k p) := by
        apply sum_congr rfl
        intro k hk
        have h := binMass_mul_succ n k p
        rw [Nat.cast_succ] at h
        linear_combination h * (k : ℝ)
      _ = _ := by rw [← mul_sum, sum_mul_binMass]; ring

/-- Centered second moment, computed as a finite weighted sum. -/
theorem sum_sq_sub_mean_mul_binMass (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) - (n : ℝ) * p) ^ 2 * binMass n k p = binVariance n p := by
  simp only [show ∀ k : ℕ, ((k : ℝ) - (n : ℝ) * p) ^ 2 * binMass n k p =
      (k : ℝ) * ((k : ℝ) - 1) * binMass n k p +
      (1 - 2 * (n : ℝ) * p) * ((k : ℝ) * binMass n k p) + ((n : ℝ) * p) ^ 2 * binMass n k p by
        intro k; ring, sum_add_distrib, ← mul_sum, sum_binMass,
    sum_mul_binMass, sum_factorial_two_mul_binMass, binVariance]
  ring

/-- At least three quarters of a binomial mass lies in the window of radius
`2 sqrt (variance + 1)` about its mean. -/
theorem central_binMass (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    3 / 4 ≤ ∑ k ∈ (range (n + 1)).filter (fun k : ℕ =>
      |(k : ℝ) - (n : ℝ) * p| ≤ 2 * Real.sqrt (binVariance n p + 1)), binMass n k p := by
  classical
  let V := binVariance n p
  let R := 2 * Real.sqrt (V + 1)
  let S := range (n + 1)
  let P (k : ℕ) := |(k : ℝ) - (n : ℝ) * p| ≤ R
  have hV : 0 ≤ V := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp (sub_nonneg.mpr hq))
  have hR : R ^ 2 = 4 * (V + 1) := by dsimp [R]; rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hsum : (∑ k ∈ S.filter P, binMass n k p) + ∑ k ∈ S.filter (fun k => ¬P k), binMass n k p = 1
    := by
    rw [sum_filter_add_sum_filter_not, sum_binMass]
  have ht : R ^ 2 * (∑ k ∈ S.filter (fun k => ¬P k), binMass n k p) ≤ V := by
    change R ^ 2 * (∑ k ∈ S.filter (fun k => ¬P k), binMass n k p) ≤ binVariance n p
    rw [mul_sum, ← sum_sq_sub_mean_mul_binMass]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg
      (s := S.filter (fun k => ¬P k)) (t := S) (filter_subset _ _) ?_)
    · intro k hk
      have hlt : R < |(k : ℝ) - (n : ℝ) * p| := lt_of_not_ge (mem_filter.mp hk).2
      have hsq := pow_le_pow_left₀ hR0 hlt.le 2
      rw [sq_abs] at hsq
      exact mul_le_mul_of_nonneg_right hsq (binMass_nonneg n k hp hq)
    · intro k _ _
      exact mul_nonneg (sq_nonneg _) (binMass_nonneg n k hp hq)
  let M := ∑ k ∈ S.filter (fun k => ¬P k), binMass n k p
  have hMB : M ≤ 1 / 4 := by
    change R ^ 2 * M ≤ V at ht
    rw [hR] at ht
    by_contra! hm
    have hh := mul_lt_mul_of_pos_left hm (show 0 < 4 * (V + 1) by linarith)
    nlinarith only [hh, ht]
  change 3 / 4 ≤ _
  linarith only [hsum, hMB]

end IrregularRegular
