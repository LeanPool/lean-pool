/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Regular

/-!
# Finite Fourier grid for multiplicative expansion

The frequency is the difference of two indices divided by 128. Averaging
over the square of indices gives a nonnegative Fejér kernel. This avoids
any truncation of an improper integral. Frequencies in the square stay
within the range of the uniform twisted prime sum estimate.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

/-- A character of the additive real line. -/
def osc (t a : ℝ) : ℂ := Complex.exp (I * ((a * t : ℝ) : ℂ))

@[simp] theorem norm_osc (t a : ℝ) : ‖osc t a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

theorem osc_add (t a b : ℝ) : osc t (a + b) = osc t a * osc t b := by
  rw [osc, osc, osc, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem osc_sub (t a b : ℝ) : osc t (a - b) = osc t a * conj (osc t b) := by
  rw [osc, osc, osc, ← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I,
    conj_ofReal]
  congr 1
  push_cast
  ring

theorem osc_sub_left (s t a : ℝ) : osc (s - t) a = osc s a * conj (osc t a) := by
  rw [osc, osc, osc, ← Complex.exp_conj, ← Complex.exp_add, map_mul, conj_I,
    conj_ofReal]
  congr 1
  push_cast
  ring

theorem osc_log_nat (u : ℝ) {n : ℕ} (hn : n ≠ 0) :
    osc u (Real.log n) = (n : ℂ) ^ ((u : ℂ) * I) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [osc, Complex.cpow_def_of_ne_zero hn', ← Complex.ofReal_natCast,
    ← Complex.ofReal_log (Nat.cast_nonneg n), ofReal_mul]
  congr 1
  ring

/-- Frequency indices in a square. -/
def grid (m : ℕ) : Finset (ℕ × ℕ) := range m ×ˢ range m

/-- The real frequency of a point of the grid. -/
def time (z : ℕ × ℕ) : ℝ := ((z.1 : ℝ) - z.2) / 128

/-- The finite geometric progression before taking the squared norm. -/
def wave (m : ℕ) (a : ℝ) : ℂ := ∑ k ∈ range m, osc ((k : ℝ) / 128) a

/-- The nonnegative finite kernel. -/
def fejer (m : ℕ) (a : ℝ) : ℝ := ‖wave m a‖ ^ 2

theorem fejer_nonneg (m : ℕ) (a : ℝ) : 0 ≤ fejer m a := sq_nonneg _

theorem grid_sum_osc (m : ℕ) (a : ℝ) :
    (∑ z ∈ grid m, osc (time z) a) = (fejer m a : ℂ) := by
  rw [fejer, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, wave, grid, sum_product,
    map_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [time, sub_div, osc_sub_left]

theorem norm_wave_le (m : ℕ) (a : ℝ) : ‖wave m a‖ ≤ m := by
  unfold wave
  refine (norm_sum_le _ _).trans ?_
  simp

theorem fejer_large {m : ℕ} {a : ℝ} (ha : (m : ℝ) * |a| ≤ 64) :
    (m : ℝ) ^ 2 ≤ 4 * fejer m a := by
  have hterm : ∀ k ∈ range m, (1 : ℝ) / 2 ≤ (osc ((k : ℝ) / 128) a).re := by
    intro k hk
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast (mem_range.mp hk).le
    have hu : ‖osc ((k : ℝ) / 128) a - 1‖ ≤ 1 / 2 := by
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * ((k : ℝ) / 128))).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / 128)]
      nlinarith [mul_le_mul_of_nonneg_right hkm (abs_nonneg a)]
    have hr := (Complex.abs_re_le_norm _).trans hu
    rw [sub_re, one_re, abs_le] at hr
    linarith [hr.1]
  have hsum := sum_le_sum hterm
  rw [sum_const, card_range, nsmul_eq_mul, ← Complex.re_sum] at hsum
  have hw := hsum.trans (Complex.re_le_norm (wave m a))
  unfold fejer
  nlinarith [sq_le_sq₀ (by positivity : 0 ≤ (m : ℝ) * (1 / 2)) (norm_nonneg (wave m a)) |>.mpr hw]

theorem wave_geom (m : ℕ) (a : ℝ) :
    wave m a = ∑ k ∈ range m, osc (1 / 128) a ^ k := by
  refine sum_congr rfl fun k _ => ?_
  rw [osc, osc, ← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem lower_osc {a : ℝ} (ha : |a| ≤ 128) :
    |a| / 256 ≤ ‖osc (1 / 128) a - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |a * (1 / 128) / 2| = |a| / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hsin := Real.mul_abs_le_abs_sin (x := a * (1 / 128) / 2) (by
    rw [hs]
    linarith [Real.pi_gt_three])
  rw [hs] at hsin
  have hp : 1 / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  nlinarith [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ |a| / 256)]

theorem wave_decay (m : ℕ) {a : ℝ} (ha : |a| ≤ 128) :
    ‖wave m a‖ * |a| ≤ 512 := by
  have hmul : ‖wave m a‖ * ‖osc (1 / 128) a - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_osc, one_pow, norm_one]
    norm_num
  nlinarith [mul_le_mul_of_nonneg_left (lower_osc ha) (norm_nonneg (wave m a))]

end Chowla.PrimeTwist.Spectrum
