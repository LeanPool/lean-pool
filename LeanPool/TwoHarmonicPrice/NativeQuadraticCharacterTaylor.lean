/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Quadratic Taylor estimate with a bounded modulus for characteristic functions -/
@[expose] public section

noncomputable section

open Complex Finset

namespace C201.Levy

/-- Maps a real angle to its complex exponential on the unit circle. -/
def phase (x : ℝ) : ℂ :=
  Complex.exp ((x : ℂ) * I)

@[simp]
theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 :=
  norm_exp_ofReal_mul_I x

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, ofReal_add, add_mul, exp_add]

/-- Gives the degree-two Taylor polynomial of the complex phase at zero. -/
def quadraticPhase (x : ℝ) : ℂ :=
  1 + (x : ℂ) * I - (x : ℂ) ^ 2 / 2

theorem phase_remainder (x : ℝ) : ‖phase x - quadraticPhase x‖ ≤ 4 * min 1 |x| * x ^ 2 := by
  have nx : ‖(x : ℂ) * I‖ = |x| := by
    simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
  by_cases h : |x| ≤ 1
  · rw [min_eq_right h]
    have b := Complex.exp_bound (x := (x : ℂ) * I) (nx.le.trans h) (n := 3) (by decide)
    have p : (∑ m ∈ range 3, ((x : ℂ) * I) ^ m / m.factorial) = quadraticPhase x := by
      norm_num [sum_range_succ, quadraticPhase, mul_pow, I_sq]
      ring
    rw [p, nx] at b
    norm_num [Nat.factorial] at b
    calc
      _ ≤ _ := b
      _ ≤ 4 * |x| * x ^ 2 := by
        rw [show |x| ^ 3 = |x| * x ^ 2 by rw [pow_succ, sq_abs, mul_comm]]
        nlinarith only [mul_nonneg (abs_nonneg x) (sq_nonneg x)]
  · rw [min_eq_left (le_of_not_ge h)]
    have b : ‖phase x - quadraticPhase x‖ ≤ 1 + (1 + |x| + x ^ 2 / 2) := by
      calc
        _ ≤ ‖phase x‖ + ‖quadraticPhase x‖ := norm_sub_le _ _
        _ ≤ 1 + ((‖(1 : ℂ)‖ + ‖(x : ℂ) * I‖) + ‖(x : ℂ) ^ 2 / 2‖) := by
          rw [norm_phase]
          apply add_le_add_right
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ = _ := by simp [norm_pow, sq_abs]
    have hx : 1 ≤ |x| := le_of_not_ge h
    have hxx : |x| ≤ x ^ 2 := by
      nlinarith only [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx), sq_abs x]
    linarith only [b, hx, hxx]

/-- The time-compensator remainder costs the square of the deterministic
cell length in the compensated time variable. -/
theorem negativeTime_remainder (c : ℝ) (hc : 0 ≤ c) (h1 : c ≤ 1) :
    |Real.exp (-c) - (1 - c)| ≤ c ^ 2 := by
  have H :=
    Real.norm_exp_sub_one_sub_id_le (x := -c) (by simpa [Real.norm_eq_abs, abs_of_nonneg hc])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc] at H
  convert H using 1
  congr 1
  ring

end C201.Levy
