/-
Copyright (c) 2026 Bernardo Quintero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bernardo Quintero
-/

module

public import LeanPool.LeeApex.Copies
public import LeanPool.LeeApex.Ordered
public import LeanPool.LeeApex.Pairing
public import LeanPool.LeeApex.Holder
public import LeanPool.LeeApex.Scale

/-! A finite bound with the leading coefficient of the random - density heuristic. -/

@[expose] public section

noncomputable section
open Finset
namespace Apex

variable {n t : ℕ} {G : Host n}

theorem weighted_lower (G : Host n) (j : ℕ) :
    (max (mass G - 84 * j * (n : ℝ) ^ 4) 0) ^ 3 ≤ (n : ℝ) ^ 7 * total G j := by
  let X := mass G - 84 * j * (n : ℝ) ^ 4
  by_cases hx : 0 < X
  · have hn : 0 < n := by
      by_contra! hz
      unfold X at hx
      obtain rfl : n = 0 := by omega
      simp [mass] at hx
    rw [max_eq_left hx.le]
    have hP := price_total G j hn X hx
    have h : X ≤ (n : ℝ) ^ 7 / X ^ 2 * total G j := by
      have he : X = mass G - 84 * j * (n : ℝ) ^ 4 := rfl
      linarith only [he, paired_sum (G := G) j hx, hP, loss_total G j]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < X ^ 2), ← pow_succ'] at h
    exact h
  rw [max_eq_right (le_of_not_gt hx), zero_pow (by decide)]
  exact mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => score_nonneg ..)

theorem moment_lower (G : Host n) (j : ℕ) :
    (max (mass G - 84 * j * (n : ℝ) ^ 4) 0) ^ 9 ≤ (n : ℝ) ^ 24 * (moment G j) ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (weighted_lower G j) 3
  rw [← pow_mul, mul_pow, ← pow_mul] at h
  refine h.trans ?_
  have hn : 0 ≤ (n : ℝ) ^ (7 * 3 : ℕ) := by positivity
  refine (mul_le_mul_of_nonneg_left (holder G j) hn).trans_eq ?_
  ring

private theorem moment_cap (hu : Uniform 5 G) (hc : ¬Cone G (t + 1)) :
    moment G 1 ≤ (n : ℝ) ^ 9 * (t : ℝ) ^ (3 / 2 : ℝ) := by
  calc
    _ ≤ ∑ _ : Fin 9 → Fin n, (t : ℝ) ^ (3 / 2 : ℝ) :=
      sum_le_sum fun f _ => Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (free_of_no_cone hu hc f)) (by norm_num)
    _ = _ := by simp

theorem cubic (hu : Uniform 5 G) (hc : ¬Cone G (t + 1)) :
    (max (120 * (G.card : ℝ) - 84 * (n : ℝ) ^ 4) 0) ^ 3 ≤ (t : ℝ) * (n : ℝ) ^ 14 := by
  rw [← mass_eq G hu]
  have h := moment_lower G 1
  rw [Nat.cast_one, mul_one] at h
  have hm : 0 ≤ moment G 1 := sum_nonneg fun _ _ => by positivity
  refine le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity) ?_
  rw [← pow_mul]
  refine h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm (moment_cap hu hc) 2)
    (by positivity : 0 ≤ (n : ℝ) ^ 24)).trans_eq ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (t : ℝ)),
    show (3 / 2 : ℝ) * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  ring

theorem upper (hu : Uniform 5 G) (hc : ¬Cone G (t + 1)) :
    120 * (G.card : ℝ) ≤ (t : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (14 / 3 : ℝ) + 84 * (n : ℝ) ^ 4 := by
  rw [← sub_le_iff_le_add]
  refine (le_max_left _ 0).trans (le_of_pow_le_pow_left₀
    (by decide : (3 : ℕ) ≠ 0) (by positivity) ?_)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ (t : ℝ)),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ (n : ℝ)),
    show (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 by norm_num,
    show (14 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
    Real.rpow_one, Real.rpow_natCast]
  exact cubic hu hc

end Apex
