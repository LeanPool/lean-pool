/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LogWeight.Convolution
public import Mathlib.Algebra.BigOperators.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cancellation of the log-weighted Liouville sum -/

@[expose] public noncomputable section
open Finset Filter Complex
open scoped ArithmeticFunction.vonMangoldt
namespace Chowla.LogWeight

variable {q : ℕ} {χ : DirichletCharacter ℂ q} {c : ℂ} {K : ℝ}

/-- The kernel estimate needed on the shorter variable of the convolution. -/
structure Saving (χ : DirichletCharacter ℂ q) (c : ℂ) (K : ℝ) : Prop where
  base : 1 ≤ K
  center : ‖c‖ ≤ K
  estimate : ∀ x : ℕ, 1 ≤ x → ‖∑ n ∈ Icc 1 x, kernel χ c n‖ ≤ K * (x : ℝ) ^ (3 / 4 : ℝ)

theorem Saving.weighted (h : Saving χ c K) (x : ℕ) :
    ‖∑ n ∈ Icc 1 x, coeff χ n * (Real.log n : ℂ)‖ ≤ 5 * K * x := by
  have hK : 0 ≤ K := zero_le_one.trans h.base
  have hc : ‖∑ n ∈ Icc 1 x, correction χ c n‖ ≤ K * x := by
    refine (norm_sum_le_of_le (Icc 1 x) (fun n _ => (norm_correction χ c n).trans
      h.center)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  rw [weighted_sum χ c]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add ?_ hc)
    (show K * (4 * x) + K * x ≤ 5 * K * x by ring_nf; exact le_rfl))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hyperbola x) hK)
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun d hd => ?_
  have h₀ : 1 ≤ x / d := Nat.div_pos (mem_Icc.mp hd).2 (mem_Icc.mp hd).1
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_one _ _)).trans
    ((h.estimate _ h₀).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by norm_num)) hK))

/-- Multiplicative phase with imaginary exponent `s * I`. -/
def phase (s : ℝ) (n : ℕ) := (n : ℂ) ^ ((s : ℂ) * I)
/-- Twisted Liouville coefficients multiplied by the phase. -/
def sequence (χ : DirichletCharacter ℂ q) (s : ℝ) (n : ℕ) := coeff χ n * phase s n

theorem phase_exp (s : ℝ) {n : ℕ} (hn : 0 < n) :
    phase s n = exp (((Real.log n * s : ℝ) : ℂ) * I) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [phase, cpow_def_of_ne_zero hn', ofReal_mul, ofReal_log
    (by positivity), ofReal_natCast, mul_assoc]

theorem phase_norm (s : ℝ) {n : ℕ} (hn : 0 < n) : ‖phase s n‖ = 1 := by
  rw [phase_exp s hn, norm_exp_ofReal_mul_I]

theorem sequence_one (χ : DirichletCharacter ℂ q) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖sequence χ s n‖ ≤ 1 := by
  rw [sequence, norm_mul, phase_norm s hn, mul_one]
  exact coeff_one _ _

theorem sequence_mul (χ : DirichletCharacter ℂ q) (s : ℝ) (d n : ℕ) :
    sequence χ s (d * n) = sequence χ s d * sequence χ s n := by
  simp only [sequence, phase, coeff_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
  ring

private theorem arc (t : ℝ) : ‖exp ((t : ℂ) * I) - 1‖ ≤ 2 * |t| := by
  by_cases h : |t| ≤ 1
  · have he : ‖(t : ℂ) * I‖ = |t| := by simp
    exact (norm_exp_sub_one_le (he.le.trans h)).trans_eq (by rw [he])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_exp_ofReal_mul_I, norm_one]
  linarith

theorem phase_step (s : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖phase s (n + 1) - phase s n‖ ≤ 2*|s| / n := by
  let t := (Real.log (n + 1) - Real.log n) * s
  have he : phase s (n + 1) - phase s n = phase s n * (exp ((t : ℂ) * I) - 1) := by
    rw [mul_sub, mul_one, phase_exp s (Nat.succ_pos _), phase_exp s hn, ← exp_add]
    congr 2
    unfold t
    push_cast
    ring
  rw [he, norm_mul, phase_norm s hn, one_mul]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog : Real.log (n + 1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div (by positivity) hn'.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    rw [add_div, div_self hn'.ne']
    ring
  have hpos : 0 ≤ Real.log (n + 1) - Real.log n :=
    sub_nonneg.mpr (Real.log_le_log hn' (le_add_of_nonneg_right zero_le_one))
  refine (arc t).trans ?_
  unfold t
  rw [abs_mul, abs_of_nonneg hpos]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog (abs_nonneg _))
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end Chowla.LogWeight
