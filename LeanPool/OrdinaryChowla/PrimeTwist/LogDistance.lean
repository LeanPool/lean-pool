/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Fejer

/-!
# Comparing logarithmic frequencies with physical distance

A close multiplicative pair contributes a fixed fraction of the maximum
kernel value. Within the ambient scale the kernel decays quadratically in
the ordinary distance.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- Quadratically decreasing weight on the line. -/
def tailWeight (r : ℝ) : ℝ := 1 / (1 + |r|) ^ 2

theorem tailWeight_nonneg (r : ℝ) : 0 ≤ tailWeight r := by unfold tailWeight; positivity

theorem log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log x - Real.log y ≤ (x - y) / y := by
  rw [← Real.log_div hx.ne' hy.ne', sub_div, div_self hy.ne']
  exact Real.log_le_sub_one_of_pos (by positivity)

theorem abs_log_sub_le {x y r : ℝ} (hr : 0 < r) (hx : r ≤ x) (hy : r ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / r := by
  have hx0 := hr.trans_le hx
  have hy0 := hr.trans_le hy
  rw [abs_le]
  constructor
  · rw [neg_le, neg_sub, abs_sub_comm x]
    exact (log_sub_le hy0 hx0).trans ((div_le_div_of_nonneg_right (le_abs_self _) hx0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hr hx))
  · exact (log_sub_le hx0 hy0).trans ((div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hr hy))

theorem abs_sub_le_log {x y R : ℝ} (hx : 0 < x) (hy : 0 < y) (hxR : x ≤ R) (hyR : y ≤ R) :
    |x - y| ≤ R * |Real.log x - Real.log y| := by
  have h₁ := (le_div_iff₀ hx).mp (log_sub_le hy hx)
  have h₂ := (le_div_iff₀ hy).mp (log_sub_le hx hy)
  have h₃ := mul_le_mul_of_nonneg_right hxR (abs_nonneg (Real.log x - Real.log y))
  have h₄ := mul_le_mul_of_nonneg_right hyR (abs_nonneg (Real.log x - Real.log y))
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (Real.log x - Real.log y)) hy.le]
  · nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (Real.log x - Real.log y)) hx.le]

theorem kernel_large_on_edge {m : ℕ} {x y p q Q Y ε : ℝ} (hQ : 0 < Q) (hY : 0 < Y)
    (hm : (m : ℝ) * ε ≤ 2 * Y) (hx : Y / 10 ≤ x) (hy : Y / 10 ≤ y)
    (hp : Q ≤ p) (hq : Q ≤ q) (hne : |p * x - q * y| ≤ ε * Q) :
    (m : ℝ) ^ 2 ≤ 4 * fejer m (Real.log x + Real.log p - (Real.log y + Real.log q)) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [add_comm (Real.log x), add_comm (Real.log y), ← Real.log_mul (hQ.trans_le hp).ne' hx0.ne',
    ← Real.log_mul (hQ.trans_le hq).ne' hy0.ne']
  apply fejer_large
  have hL := abs_log_sub_le (show 0 < Q * (Y / 10) by positivity)
    (mul_le_mul hp hx (by positivity) (hQ.trans_le hp).le)
    (mul_le_mul hq hy (by positivity) (hQ.trans_le hq).le)
  refine (mul_le_mul_of_nonneg_left (hL.trans (div_le_div_of_nonneg_right hne
    (by positivity))) (Nat.cast_nonneg m)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hm hQ.le]

theorem kernel_decay_on_scale {m : ℕ} {x y Y : ℝ} (hY : 0 < Y) (hm : Y ≤ (m : ℝ))
    (hx : Y / 10 ≤ x ∧ x ≤ 10 * Y) (hy : Y / 10 ≤ y ∧ y ≤ 10 * Y) :
    fejer m (Real.log x - Real.log y) ≤ (5121 * (m : ℝ)) ^ 2 * tailWeight (x - y) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hlog : |Real.log x - Real.log y| ≤ 128 := by
    refine (abs_log_sub_le (by positivity) hx.1 hy.1).trans ?_
    rw [div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hdec := wave_decay m hlog
  have hxy := abs_sub_le_log hx0 hy0 hx.2 hy.2
  have hterm : ‖wave m (Real.log x - Real.log y)‖ * |x - y| ≤ 5120 * Y := by
    refine (mul_le_mul_of_nonneg_left hxy (norm_nonneg _)).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hdec hY.le]
  rw [tailWeight, ← mul_div_assoc, mul_one, le_div_iff₀ (by positivity), fejer, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_wave_le m (Real.log x - Real.log y)]) _

end Chowla.PrimeTwist.Spectrum
