/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativePulse
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-! # Seed and cancellation polynomials for the normalized integer pulse -/

@[expose] public section

namespace C200.Entropy.Pulse

open Polynomial

/-- Seed polynomial (1+X²)^n of Appendix C, with integer forcing coefficients. -/
noncomputable def seed (n : ℕ) : Polynomial ℤ := (1 + X ^ 2) ^ n

/-- A later copy subtracted from the original, coefficients still integral. -/
noncomputable def improve (r : ℕ) (p : Polynomial ℤ) : Polynomial ℤ := (1 - X ^ r) * p

/-- Polynomial amplitude evaluated at the actual C200 root, not at a surrogate angle. -/
noncomputable def amp (p : Polynomial ℤ) : ℝ := ‖p.eval₂ (Int.castRingHom ℂ) root‖

/-- The exact zero-start pulse tail from a polynomial is controlled by its amplitude. -/
theorem polynomial_tail (p : Polynomial ℤ) (n : ℕ) (hn : p.natDegree ≤ n) :
    2 * root.im * |phase p.coeff n| ≤ amp p := by
  have h := open_register_tail p.coeff p.natDegree (fun i hi => coeff_eq_zero_of_natDegree_lt hi) hn
  simpa [amp, forceEval, eval₂_eq_sum_range] using h

/-- The initial amplitude is exactly 2 to the power minus n, not merely bounded
by a convergence or generic equidistribution estimate. -/
theorem seed_amplitude (n : ℕ) : amp (seed n) = (1 / 2 : ℝ) ^ n := by
  have h : 1 + root ^ 2 = root / 2 := by linear_combination root_poly / 2
  simp only [amp, seed, eval₂_pow, eval₂_add, eval₂_one, eval₂_X, h]
  rw [Complex.norm_pow, Complex.norm_div, root_norm]
  norm_num

/-- The seed response begins with the exact half-phase. -/
theorem seed_pivot (n : ℕ) : phase (seed n).coeff 1 = 1 / 2 := by
  apply pivot
  simp [seed, coeff_zero_eq_eval_zero]

/-- Cancellation changes the size of the tail by exactly the return distance. -/
theorem improve_amplitude (r : ℕ) (p : Polynomial ℤ) :
    amp (improve r p) = ‖1 - root ^ r‖ * amp p := by
  simp [amp, improve, eval₂_mul, Complex.norm_mul]

/-- With a positive shift the refined response has the same half-phase at its pivot. -/
theorem improve_pivot (r : ℕ) (hr : 0 < r) (p : Polynomial ℤ) (hp : p.coeff 0 = 1) :
    phase (improve r p).coeff 1 = 1 / 2 := by
  apply pivot
  rw [coeff_zero_eq_eval_zero] at hp ⊢
  simp [improve, Nat.ne_of_gt hr, hp]

/-- All shifted-polynomial coefficients vanish past the degree-plus-shift budget. -/
theorem improve_degree (r : ℕ) (p : Polynomial ℤ) :
    (improve r p).natDegree ≤ r + p.natDegree := by
  apply (Polynomial.natDegree_mul_le (p := (1 : Polynomial ℤ) - X ^ r) (q := p)).trans
  apply Nat.add_le_add_right
  exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

/-- The seed has a core of at most 2n+2 sites under the manuscript's convention. -/
theorem seed_degree (n : ℕ) : (seed n).natDegree ≤ 2 * n := by
  unfold seed
  have h : ((1 + X ^ 2 : Polynomial ℤ)).natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
    (by simp)
  rw [Nat.mul_comm 2 n]
  exact Polynomial.natDegree_pow_le_of_le n h

/-- A multiple of a good return has error at most the multiplicity times the old error. -/
theorem multiple_return (q m : ℕ) : ‖1 - root ^ (q * m)‖ ≤ m * ‖1 - root ^ q‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, pow_add]
    have eq : 1 - root ^ (q * m) * root ^ q = (1 - root ^ (q * m)) + root ^ (q * m) * (1 - root ^
      q) := by ring
    rw [eq]
    calc
      _ ≤ ‖1 - root ^ (q * m)‖ + ‖root ^ (q * m) * (1 - root ^ q)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [Complex.norm_mul, Complex.norm_pow, root_norm, one_pow, one_mul, Nat.cast_succ]
        linarith

end C200.Entropy.Pulse
