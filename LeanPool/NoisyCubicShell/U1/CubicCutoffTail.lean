/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic

/-! # Cubic Cutoff Tail -/

@[expose] public section

namespace U1.N5

open Finset

private theorem inversePower_le_difference (x : ℝ) (hx : 0 < x) (k : ℕ) :
    1 / (1 + x) ^ (k + 2) ≤ 1 / x ^ (k + 1) - 1 / (x + 1) ^ (k + 1) := by
  rw [add_comm 1 x, pow_succ (x + 1) (k + 1)]
  have h₁ : 0 < x ^ (k + 1) := pow_pos hx _
  have h₂ : 0 < (x + 1) ^ (k + 1) := by positivity
  rw [le_sub_iff_add_le]
  calc
    _ = (x + 2) / ((x + 1) ^ (k + 1) * (x + 1)) := by
      field_simp
      ring
    _ ≤ 1 / x ^ (k + 1) := by
      rw [div_le_div_iff₀ (mul_pos h₂ (by positivity)) h₁, one_mul]
      have hpow : x ^ k ≤ (x + 1) ^ k := pow_le_pow_left₀ hx.le (by linarith) _
      calc
        _ = (x * (x + 2)) * x ^ k := by rw [pow_succ]; ring
        _ ≤ (x + 1) ^ 2 * x ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          nlinarith
        _ ≤ (x + 1) ^ 2 * (x + 1) ^ k :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := by rw [pow_succ (x + 1) k, pow_two]; ring

/-- Finite uniform tail for the polynomial rates, independent of the final cutoff. -/
theorem cutoff_inversePower_tail {L M : ℕ} (hL : 0 < L) (hLM : L ≤ M) (k : ℕ) :
    (∑ l ∈ Ico L M, 1 / (1 + (l : ℝ)) ^ (k + 2)) ≤ 1 / (L : ℝ) ^ (k + 1) :=
  by
  let f (n : ℕ) : ℝ := 1 / (n : ℝ) ^ (k + 1)
  calc
    _ ≤ ∑ l ∈ Ico L M, (f l - f (l + 1)) :=
      by
      refine sum_le_sum fun l hl => ?_
      have hp : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hL.trans_le (mem_Ico.mp hl).1
      simpa only [f, Nat.cast_add, Nat.cast_one] using inversePower_le_difference l hp k
    _ = f L - f M :=
      by
      rw [sum_Ico_eq_sub _ hLM, sum_range_sub', sum_range_sub']
      ring
    _ ≤ _ := sub_le_self _ (by dsimp [f]; positivity)

end U1.N5
