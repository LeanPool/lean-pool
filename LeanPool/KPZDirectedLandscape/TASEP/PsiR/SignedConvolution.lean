/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Newton.Coefficients
import Mathlib.Data.Nat.Choose.Sum

/-! The finite binomial convolution of the signed exponential coefficients. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

private theorem poissonCoeff_nat_index (t : ℝ) (n : ℕ) :
    poissonCoeff t (n : ℤ) = Real.exp (-t) * t ^ n / (n.factorial : ℝ) := by
  rw [poissonCoeff, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]

private theorem poissonCoeff_mul_nat_indices (s t : ℝ) (n j : ℕ) (hj : j ≤ n) :
    poissonCoeff s ((n - j : ℕ) : ℤ) * poissonCoeff t (j : ℤ) =
      (Real.exp (-(s + t)) / (n.factorial : ℝ)) *
        (t ^ j * s ^ (n - j) * (n.choose j : ℝ)) := by
  have hn : n - j + j = n := Nat.sub_add_cancel hj
  have hfac := Nat.add_choose_mul_factorial_mul_factorial (n - j) j
  rw [hn] at hfac
  have hfacR := congrArg (fun m : ℕ => (m : ℝ)) hfac
  push_cast at hfacR
  simp only [poissonCoeff_nat_index]
  rw [show -(s + t) = -s + -t by ring, Real.exp_add, ← hfacR]
  have hi : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  have hj' : (j.factorial : ℝ) ≠ 0 := by positivity
  have hc : (n.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  field_simp

/-- The coefficient of degree `n` in the product of two signed-time exponentials. -/
theorem poissonCoeff_sum_mul_nat (s t : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      poissonCoeff s ((n - j : ℕ) : ℤ) * poissonCoeff t (j : ℤ)) =
        poissonCoeff (s + t) (n : ℤ) := by
  calc
    _ = ∑ j ∈ Finset.range (n + 1),
        (Real.exp (-(s + t)) / (n.factorial : ℝ)) *
          (t ^ j * s ^ (n - j) * (n.choose j : ℝ)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      exact poissonCoeff_mul_nat_indices s t n j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    _ = _ := by
      rw [← Finset.mul_sum, ← add_pow, add_comm t s, poissonCoeff_nat_index]
      ring

end KPZDirectedLandscape.TASEP
