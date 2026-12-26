/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum

/-! Real bounds for the binomial factors in the visit-list count. -/

public section

namespace FPPLattice

private theorem intSparse_choose_mul_pow_le (u l : ℕ) (hlu : l ≤ u)
    {x : ℝ} (hx : 0 ≤ x) :
    (u.choose l : ℝ) * x ^ l ≤ (x + 1) ^ u := by
  rw [add_pow]
  conv_lhs => rw [mul_comm]
  simpa only [one_pow, mul_one] using
    (Finset.single_le_sum (f := fun i ↦ x ^ i * (1 : ℝ) ^ (u - i) * (u.choose i : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlu)))

private theorem intSparse_choose_le (u l : ℕ) (hl : 0 < l) (hlu : l ≤ u) :
    (u.choose l : ℝ) ≤ (3 * (u : ℝ) / l) ^ l := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hl.trans_le hlu
  let x : ℝ := l / u
  have hx : 0 < x := div_pos hl' hu'
  have hexp : (x + 1) ^ u ≤ Real.exp (l : ℝ) := by
    calc
      (x + 1) ^ u ≤ (Real.exp x) ^ u :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) u
      _ = Real.exp (l : ℝ) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        dsimp only [x]
        field_simp
  have hthree : Real.exp (l : ℝ) ≤ (3 : ℝ) ^ l := by
    rw [← mul_one (l : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le l
  have h := (intSparse_choose_mul_pow_le u l hlu hx.le).trans (hexp.trans hthree)
  calc
    (u.choose l : ℝ) ≤ (3 : ℝ) ^ l / x ^ l := (le_div_iff₀ (pow_pos hx _)).mpr h
    _ = (3 * (u : ℝ) / l) ^ l := by
      rw [← div_pow]
      congr 1
      dsimp only [x]
      field_simp

theorem intSparse_choose_product_le (k l D : ℕ) (hl : 0 < l) (hlk : l ≤ k) (hk : k ≤ D) :
    ((k.choose l * 2 ^ l * (D + l).choose l : ℕ) : ℝ) ≤
      (32 * (D : ℝ) / l) ^ (2 * l) := by
  have hlD : l ≤ D := hlk.trans hk
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hk' : (k : ℝ) ≤ D := by exact_mod_cast hk
  have hDl : ((D + l : ℕ) : ℝ) ≤ 2 * D := by
    have hlD' : (l : ℝ) ≤ D := by exact_mod_cast hlD
    rw [Nat.cast_add, two_mul]
    exact add_le_add_right hlD' _
  have h₁ : (k.choose l : ℝ) ≤ (3 * (D : ℝ) / l) ^ l :=
    (intSparse_choose_le k l hl hlk).trans
      (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk' (by norm_num)) hl'.le) _)
  have h₂ : ((D + l).choose l : ℝ) ≤ (6 * (D : ℝ) / l) ^ l := by
    refine (intSparse_choose_le (D + l) l hl (Nat.le_add_left _ _)).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    apply div_le_div_of_nonneg_right _ hl'.le
    calc
      3 * ((D + l : ℕ) : ℝ) ≤ 3 * (2 * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hDl (by norm_num)
      _ = 6 * (D : ℝ) := by ring
  push_cast
  calc
    (k.choose l : ℝ) * (2 : ℝ) ^ l * ((D + l).choose l : ℝ)
        ≤ (3 * (D : ℝ) / l) ^ l * (2 : ℝ) ^ l * (6 * (D : ℝ) / l) ^ l := by
          gcongr
    _ = ((3 * (D : ℝ) / l) * 2 * (6 * (D : ℝ) / l)) ^ l := by
      simp only [mul_pow]
    _ ≤ ((32 * (D : ℝ) / l) ^ 2) ^ l := by
      apply pow_le_pow_left₀ (by positivity)
      rw [show (3 * (D : ℝ) / l) * 2 * (6 * (D : ℝ) / l) =
        36 * ((D : ℝ) / l) ^ 2 by ring,
        show (32 * (D : ℝ) / l) ^ 2 = 1024 * ((D : ℝ) / l) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    _ = (32 * (D : ℝ) / l) ^ (2 * l) := (pow_mul _ _ _).symm

end FPPLattice
