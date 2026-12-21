/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.HTraffic
public import LeanPool.BinaryMovieApproximation.A62U12.NUniformClock

/-! Nonnegative uniformized power-series midpoint, and the distinct
inverse-square peak floor from three guarded bin masses. -/

@[expose] public section
noncomputable section
namespace A62U12
theorem geom_logconvex (v : ℕ → ℝ) (h0 : ∀ n, 0 ≤ v n) {t q A B C : ℝ}
    (ht : 0 < t) (hq : 0 < q)
    (hA : HasSum (fun n => v n * (t / q) ^ n) A) (hB : HasSum (fun n => v n * t ^ n) B)
    (hC : HasSum (fun n => v n * (q * t) ^ n) C) : B^2 ≤ A*C := by
  apply le_of_tendsto_of_tendsto' (hB.tendsto_sum_nat.pow 2) (hA.tendsto_sum_nat.mul
    hC.tendsto_sum_nat)
  intro N
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro n _; positivity [h0 n]
  · intro n _; positivity [h0 n]
  · intro n _; apply le_of_eq
    have hd : (t/q)*(q*t) = t*t := by field_simp
    calc
      _ = v n^2 * (t*t)^n := by rw [mul_pow]; ring
      _ = _ := by rw [← hd,mul_pow]; ring

/-- Power series with coefficients `v n`, damped by the exponential holding factor. -/
def ErlangMark (v : ℕ → ℝ) (rate t : ℝ) :=
  Real.exp (-rate*t) * ∑' n, v n*t^n

theorem erlang_density_midpoint (v : ℕ → ℝ) (h0 : ∀ n, 0 ≤ v n) (rate : ℝ) {t q : ℝ}
    (ht : 0 < t) (hq : 0 < q) (hs : ∀ s : ℝ, 0 < s → Summable (fun n => v n * s^n)) :
    (ErlangMark v rate t)^2 ≤ Real.exp (rate*t*(q+1/q-2)) *
      ErlangMark v rate (t/q) * ErlangMark v rate (q*t) := by
  have hp := geom_logconvex v h0 ht hq ((hs _ (div_pos ht hq)).hasSum)
    ((hs _ ht).hasSum) ((hs _ (mul_pos hq ht)).hasSum)
  unfold ErlangMark; rw [mul_pow]
  have he : Real.exp (rate*t*(q+1/q-2))*Real.exp (-rate*(t/q))*Real.exp (-rate*(q*t)) =
      Real.exp (-rate*t)^2 := by
    rw [← Real.exp_add,← Real.exp_add,sq,← Real.exp_add]; congr 1; ring
  have hh := mul_le_mul_of_nonneg_left hp (sq_nonneg (Real.exp (-rate*t)))
  convert hh using 1; rw [← he]; ring

theorem inverse_square_peak {X Y Z δ rate b u m ε h : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hu : 0 < u) (hm : 0 < m) (hε : 0 < ε) (hZ0 : 0 ≤ Z) (hX : X ≤ δ) (hY : 15 * δ ≤ Y)
    (hZ : Z ≤ 65 * δ) (hP : Y ^ 2 ≤ Real.exp (rate * h ^ 2 / b) * (X * Z)) (hd : δ = ε / u)
    (hh : h = 16 * δ / m) : b * (u * m) ^ 2 * Real.log (45 / 13) / (256 * ε ^ 2) ≤ rate := by
  have hXZ := mul_le_mul hX hZ hZ0 hδ.le
  have hEP := mul_le_mul_of_nonneg_left hXZ (Real.exp_pos (rate * h ^ 2 / b)).le
  have hs := pow_le_pow_left₀ (show 0 ≤ 15 * δ by positivity) hY 2
  have hx : (45 / 13 : ℝ) ≤ Real.exp (rate * h ^ 2 / b) := by
    by_contra! hn
    have hneg := mul_lt_mul_of_pos_right hn (sq_pos_of_pos hδ)
    nlinarith [hP, hEP]
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 45 / 13) hx
  rw [Real.log_exp, hh, hd] at hl
  field_simp [hu.ne', hm.ne', hb.ne', hε.ne'] at hl ⊢
  nlinarith
end A62U12
