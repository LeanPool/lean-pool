/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.TypeStar

/-! Propagate the lower bound for the three - halves moment to every higher power. -/

@[expose] public section

namespace Apex
open Finset Real

variable {I : Type*} [Fintype I] {s : ℝ}

theorem moment_power (d : I → ℕ) (hs : 0 ≤ s)
    (hm : (Fintype.card I : ℝ) ^ 2 * s ^ 3 ≤ (∑ i, (d i : ℝ) ^ (3 / 2 : ℝ)) ^ 2)
    {p : ℝ} (hp : 3 / 2 ≤ p) :
    (Fintype.card I : ℝ) * s ^ p ≤ ∑ i, (d i : ℝ) ^ p := by
  by_cases hi : Fintype.card I = 0
  · rw [hi, Nat.cast_zero, zero_mul]
    exact sum_nonneg fun _ _ => by positivity
  have hn : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi)
  have ht : s ^ (3 / 2 : ℝ) ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i, (d i : ℝ) ^ (3 / 2 : ℝ) := by
    rw [le_inv_mul_iff₀ hn]
    refine le_of_sq_le_sq ?_ (sum_nonneg fun _ _ => by positivity)
    rw [mul_pow, ← rpow_mul_natCast hs, show (3 / 2 : ℝ) * ↑(2 : ℕ) = ↑(3 : ℕ) by norm_num,
      rpow_natCast]
    exact hm
  have hq : 1 ≤ p / (3 / 2) := (one_le_div (by norm_num : (0 : ℝ) < 3 / 2)).mpr hp
  have hj := rpow_arith_mean_le_arith_mean_rpow univ (fun _ : I => (Fintype.card I : ℝ)⁻¹)
    (fun i => (d i : ℝ) ^ (3 / 2 : ℝ)) (fun _ _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    (fun _ _ => by positivity) hq
  have he (x : ℝ) (hx : 0 ≤ x) : (x ^ (3 / 2 : ℝ)) ^ (p / (3 / 2)) = x ^ p := by
    rw [← rpow_mul hx, mul_div_cancel₀ p (by norm_num)]
  simp only [← mul_sum, he _ (Nat.cast_nonneg _)] at hj
  rw [← le_inv_mul_iff₀ hn, ← he s hs]
  exact (rpow_le_rpow (by positivity) ht (zero_le_one.trans hq)).trans hj

theorem moment_two (d : I → ℕ) (hs : 0 ≤ s)
    (hm : (Fintype.card I : ℝ) ^ 2 * s ^ 3 ≤ (∑ i, (d i : ℝ) ^ (3 / 2 : ℝ)) ^ 2) :
    (Fintype.card I : ℝ) * s ^ 2 ≤ ∑ i, (d i : ℝ) ^ 2 := by
  simpa only [rpow_two] using moment_power d hs hm (p := 2) (by norm_num)

end Apex
