/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Square
import Mathlib.Tactic.FieldSimp

/-! # The coefficient form of the polynomial comparison

Convert the integer Horner polynomial to a sum indexed by the cycle count
and divide out its scale.
-/

public section

namespace LiebAll.Cycles

open Finset Real

private theorem egf_div_factorial (p : List ℕ) (x : ℝ) (k : ℕ) :
    egf p x k / k.factorial =
      ∑ i ∈ range p.length, ((p[i]?.getD 0 : ℕ) : ℝ) * x^i / (k+i).factorial := by
  induction p generalizing k with
  | nil => simp only [egf, zero_div, List.length_nil, range_zero, sum_empty]
  | cons c q ih =>
    rw [egf, List.length_cons, sum_range_succ', add_div, add_comm]
    simp only [List.getElem?_cons_zero, Option.getD_some, pow_zero, mul_one, add_zero,
      List.getElem?_cons_succ]
    congr 1
    have hk : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [show x / (k + 1 : ℝ) * egf q x (k+1) / k.factorial =
      x * (egf q x (k+1) / (k+1).factorial) by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp]
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show k + 1 + i = k + (i+1) by omega, pow_succ]
    ring

theorem egf_eq_sum (p : List ℕ) (x : ℝ) :
    egf p x = ∑ i ∈ range p.length, ((p[i]?.getD 0 : ℕ) : ℝ) * x^i / i.factorial := by
  simpa only [Nat.factorial_zero, Nat.cast_one, div_one, zero_add]
    using egf_div_factorial p x 0

/-- The comparison passes to every real polynomial with smaller coefficients,
including polynomials with signed coefficients. -/
theorem sum_le_egf (p : List ℕ) (c : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    {S : ℕ} (hc : ∀ i < p.length, c i ≤ (p[i]?.getD 0 : ℕ) / (S : ℝ)) :
    (∑ i ∈ range p.length, c i * x^i / i.factorial) ≤ egf p x / S := by
  rw [egf_eq_sum, div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro i hi
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc i (mem_range.mp hi)) (pow_nonneg hx i))
    (Nat.cast_nonneg _))
  exact le_of_eq (by ring)

namespace Square

theorem coeffs_length : coeffs.length = 73 := by decide +kernel

/-- Square comparison in coefficient form. -/
theorem sum_comparison (c : ℕ → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (hc : ∀ i < 73, c i ≤ (coeffs[i]?.getD 0 : ℕ) / (unitScale : ℝ)) :
    (∑ i ∈ range 73, c i * x^i / i.factorial) ≤
      exp (max (max (279849 / 5000000 * x) (1/10 * x - 306/125))
        (max (3/25 * x - 18/5) (7/50 * x - 936/125))) := by
  have hs : 0 < unitScale := by decide +kernel
  rw [← coeffs_length] at hc ⊢
  apply (sum_le_egf coeffs c hx hc).trans
  apply (div_le_iff₀ (by exact_mod_cast hs : (0:ℝ) < unitScale)).mpr
  rw [mul_comm]
  exact comparison hx

end Square

end LiebAll.Cycles
