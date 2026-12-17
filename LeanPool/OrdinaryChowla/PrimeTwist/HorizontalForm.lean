/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.ChartCoordinates

/-!
# Returning to the original time interval

A small integer combination of the logarithmic horizontal direction
controls the same combination of the original polynomial coordinates
on the entire local interval.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} [Fintype α]
  {W : α → ℝ} {D L h x Y t K : ℝ} {N : ℕ}

/-- Logarithmic chart coordinate corresponding to the physical position `t`. -/
def localTime (h x Y t : ℝ) : ℝ := Y * Real.log (t / (h * x))

theorem localTime_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h * x| ≤ h) : |localTime h x Y t| ≤ 2 := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (Y / 2) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (Y / 2) ≤ h * x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
    (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
  exact le_of_eq (by field_simp)

theorem localTime_point (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h * x| ≤ h) : chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have ht₀ : 0 < t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
    mul_div_cancel₀ _ (by positivity)]

/-- Error bound for evaluating a bounded form on the horizontal coordinates. -/
def formSize (r : ℕ) (D L K : ℝ) : ℝ := (r : ℝ) * D * K + 2 * L

theorem form_bound (hY : 2 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    {m : α → ℤ} (hm : ∀ r, |(m r : ℝ)| ≤ D) (hD : 0 ≤ D)
    (hL : |∑ r, (m r : ℝ) * W r| ≤ L)
    {v : ℕ → α → ℝ} (hv : ∀ u, |u| ≤ 2 →
      ∀ r, |chartResidual W u (vectorEval N v (chartPoint h x Y u)) r| ≤ K)
    (ht : |t - h * x| ≤ h) :
    |∑ r, (m r : ℝ) * vectorEval N v t r| ≤ formSize (Fintype.card α) D L K := by
  let u := localTime h x Y t
  have hu := localTime_bound hY hx hh ht
  have hf := hv u hu
  rw [show chartPoint h x Y u = t from localTime_point hY hx hh ht] at hf
  let e := chartResidual W u (vectorEval N v t)
  have he : ∀ r, vectorEval N v t r = e r + u * W r :=
    fun r => (sub_add_cancel _ _).symm
  have hid : (∑ r, (m r : ℝ) * vectorEval N v t r) =
      (∑ r, (m r : ℝ) * e r) + u * ∑ r, (m r : ℝ) * W r := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [he r]
    ring
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : α, D * K := by
        exact sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (hm i) (hf i) (abs_nonneg _) hD
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  · rw [abs_mul]
    exact mul_le_mul hu hL (abs_nonneg _) (by norm_num)

end Chowla.PrimeTwist.Spectrum
