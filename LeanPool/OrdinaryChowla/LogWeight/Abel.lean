/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Twisting and removal of the logarithmic weight

Summation by parts costs at most a linear factor in the frequency.
The log deficit on a subinterval is bounded by its sum over the complete
prefix, so the estimate holds uniformly in the lower endpoint.
-/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {K : ℝ}

private theorem start (f : ℕ → ℂ) (hf : f 0 = 0) (x : ℕ) :
    ∑ n ∈ Icc 1 x, f n = ∑ n ∈ range (x + 1), f n := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sub _ (by omega)]
  simp [hf]

theorem Saving.twisted (h : Saving χ c K) (s : ℝ) (x : ℕ) :
    ‖∑ n ∈ Icc 1 x, sequence χ s n * (Real.log n : ℂ)‖ ≤ 10 * K * (1+|s|) * x := by
  have hK : 0 ≤ K := zero_le_one.trans h.base
  by_cases hx : x = 0
  · simp [hx]
  let g (n : ℕ) := coeff χ n * (Real.log n : ℂ)
  have h0 : g 0 = 0 := by simp [g]
  have hp (y : ℕ) : ‖∑ n ∈ range (y + 1), g n‖ ≤ 5 * K * y :=
    (congrArg norm (start g h0 y).symm).le.trans (h.weighted _)
  have he : (∑ n ∈ Icc 1 x, sequence χ s n * (Real.log n : ℂ)) =
      ∑ n ∈ Ico 1 (x + 1), phase s n • g n := by
    rw [Ico_add_one_right_eq_Icc]
    exact sum_congr rfl fun n _ => by rw [smul_eq_mul, sequence]; unfold g; ring
  rw [he, sum_Ico_by_parts _ _ (by omega)]
  simp only [Nat.add_sub_cancel, sum_range_one, h0, mul_zero, sub_zero, smul_eq_mul]
  have h₁ : ‖phase s x * ∑ n ∈ range (x + 1), g n‖ ≤ 5 * K * x := by
    rw [norm_mul, phase_norm s (Nat.pos_of_ne_zero hx), one_mul]
    exact hp x
  refine (norm_sub_le _ _).trans ((add_le_add h₁ (show
    ‖∑ i ∈ Ico 1 x, (phase s (i + 1) - phase s i) * ∑ n ∈ range (i + 1), g n‖ ≤
        (x : ℝ) * (10 * K*|s|) from ?_)).trans ?_)
  swap
  · linarith only [mul_nonneg hK (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]
  refine (norm_sum_le_of_le _ (fun i hi => show
    ‖(phase s (i + 1) - phase s i) * ∑ n ∈ range (i + 1), g n‖ ≤ 10 * K*|s| from ?_)).trans ?_
  swap
  · rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  have hi' : 0 < i := (mem_Ico.mp hi).1
  rw [norm_mul]
  exact (mul_le_mul (phase_step s hi') (hp i) (norm_nonneg _) (by positivity)).trans_eq
    (by field_simp; ring)

theorem interval_of_prefix (f : ℕ → ℂ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, f n = (∑ n ∈ Icc 1 b, f n) - ∑ n ∈ Icc 1 (a - 1), f n := by
  simp only [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel ha]
  rw [sum_Ico_eq_sub _ (show a ≤ b + 1 by omega),
    sum_Ico_eq_sub _ (show 1 ≤ b + 1 by omega), sum_Ico_eq_sub _ ha]
  ring

theorem Saving.log_bound (h : Saving χ c K) (s : ℝ) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log b * ‖∑ n ∈ Icc a b, sequence χ s n‖ ≤ 28 * K * (1+|s|) * b := by
  have hK : 0 ≤ K := zero_le_one.trans h.base
  have hb : 1 ≤ b := ha.trans hab
  have hblog := Real.log_nonneg (show 1 ≤ (b : ℝ) by exact_mod_cast hb)
  have he : (Real.log b : ℂ) * ∑ n ∈ Icc a b, sequence χ s n =
      (∑ n ∈ Icc a b, sequence χ s n * (Real.log n : ℂ)) +
        ∑ n ∈ Icc a b, sequence χ s n * ((Real.log b - Real.log n : ℝ) : ℂ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [ofReal_sub]; ring
  have h₁ : ‖∑ n ∈ Icc a b, sequence χ s n * (Real.log n : ℂ)‖ ≤
      20 * K * (1+|s|) * b := by
    rw [interval_of_prefix _ ha hab]
    refine (norm_sub_le _ _).trans ((add_le_add (h.twisted s b) (h.twisted s (a - 1))).trans ?_)
    have hn := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      (show a - 1 ≤ b by omega)) (by positivity : 0 ≤ 10 * K * (1+|s|))
    linarith only [hn]
  have h₂ : ‖∑ n ∈ Icc a b, sequence χ s n * ((Real.log b - Real.log n : ℝ) : ℂ)‖ ≤
      8 * (b : ℝ) := by
    have hlog (i : ℕ) (hi : i ∈ Icc 1 b) : 0 ≤ Real.log b - Real.log i :=
      sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hi).1)
        (Nat.cast_le.mpr (mem_Icc.mp hi).2))
    refine le_trans ?_ (log_deficit b)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc ha le_rfl)
      (fun i hi _ => hlog i hi))
    refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hlog i (Icc_subset_Icc ha le_rfl hi))]
    exact mul_le_of_le_one_left (hlog i (Icc_subset_Icc ha le_rfl hi))
      (sequence_one χ s (ha.trans (mem_Icc.mp hi).1))
  have h₃ := (congrArg norm he).le.trans ((norm_add_le _ _).trans (add_le_add h₁ h₂))
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hblog] at h₃
  have h₄ := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le h.base (le_add_of_nonneg_right (abs_nonneg s)))
    (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  linarith only [h₃, h₄]

end Chowla.LogWeight
