/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermitePhysicalMatrix
public import Mathlib.Data.Nat.Choose.Basic

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Polynomial

namespace C112.Hermite

/-- The central-binomial weight in (A3). -/
def c (j : ℕ) : ℝ := Real.sqrt (((2 * j).choose j : ℝ) / 4 ^ j)

/-- The even normalized Hermite datum in (A3). -/
def p (j : ℕ) : ℝ := (-1 : ℝ) ^ j * Real.pi ^ (-(1 / 4 : ℝ)) * c j

/-- The odd derivative datum in (A3). -/
def r (t : ℕ) : ℝ := Real.sqrt (4 * t + 2) * p t

private lemma normFactor_pos (n : ℕ) : 0 < normFactor n := by
  unfold normFactor
  positivity

private lemma raw_even_zero (j : ℕ) :
    raw (2 * j) 0 = (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) / (j.factorial : ℝ) := by
  unfold raw polynomialGaussian
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, Real.exp_zero, mul_one]
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
      oscillatorPolynomial_succ 1 (2 * j + 1), oscillatorPolynomial_derivative]
    simp only [eval_sub, eval_mul, eval_C, eval_X, mul_zero, zero_mul, zero_sub]
    rw [ih, Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j),
      Nat.factorial_succ j, pow_succ]
    push_cast
    have h : (j.factorial : ℝ) ≠ 0 := by positivity
    have h' : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

private lemma sqrt_choose (j : ℕ) :
    Real.sqrt ((2 * j).factorial : ℝ) = Real.sqrt ((2 * j).choose j : ℝ) * (j.factorial : ℝ) := by
  have hj : 2 * j - j = j := by omega
  have h := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
  rw [hj, mul_assoc, ← pow_two] at h
  have hc : ((2 * j).choose j : ℝ) * (j.factorial : ℝ) ^ 2 = ((2 * j).factorial : ℝ) := by
    exact_mod_cast h
  rw [← hc, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

private lemma c_factor (j : ℕ) : c j = Real.sqrt ((2 * j).choose j : ℝ) / 2 ^ j := by
  have h4 : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [c, h4, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity)]

private lemma piFactor : (Real.sqrt (Real.sqrt Real.pi))⁻¹ = Real.pi ^ (-(1 / 4 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_nonneg,
    Real.rpow_neg Real.pi_nonneg]
  norm_num

theorem mode_even_zero (j : ℕ) : mode (2 * j) 0 = p j := by
  have h2 : (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j) ^ 2 := by rw [Nat.mul_comm 2 j, pow_mul]
  rw [mode, raw_even_zero, normFactor, h2, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity), sqrt_choose, p, ← piFactor, c_factor]
  have hA : ((2 * j).factorial : ℝ) =
      (Real.sqrt ((2 * j).choose j : ℝ) * (j.factorial : ℝ)) ^ 2 := by
    rw [← sqrt_choose, Real.sq_sqrt (by positivity)]
  have hC : 0 < ((2 * j).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hCs : Real.sqrt ((2 * j).choose j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hC).ne'
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ j ≠ 0 := by positivity
  have hpi : Real.sqrt (Real.sqrt Real.pi) ≠ 0 := by positivity
  rw [hA]
  field_simp


private lemma normFactor_succ (n : ℕ) :
    normFactor (n + 1) = Real.sqrt (2 * ((n : ℝ) + 1)) * normFactor n := by
  have h : (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) =
      (2 * ((n : ℝ) + 1)) * ((2 : ℝ) ^ n * (n.factorial : ℝ)) := by
    rw [pow_succ, Nat.factorial_succ n]
    push_cast
    ring
  rw [normFactor, h, Real.sqrt_mul (by positivity), normFactor]
  ring

theorem mode_odd_deriv_zero (t : ℕ) : deriv (mode (2 * t + 1)) 0 = r t := by
  have h : deriv (raw (2 * t + 1)) 0 = (4 * t + 2 : ℝ) * raw (2 * t) 0 := by
    have e := oscillatorGaussian_lowering 1 (2 * t) 0
    change 1 * 0 * raw (2 * t + 1) 0 + deriv (raw (2 * t + 1)) 0 =
      (2 * 1 * ((2 * t : ℕ) + 1)) * raw (2 * t) 0 at e
    push_cast at e
    nlinarith only [e]
  have hs : normFactor (2 * t + 1) = Real.sqrt (4 * t + 2) * normFactor (2 * t) := by
    rw [normFactor_succ]
    push_cast
    ring_nf
  rw [(mode_hasDerivAt (2 * t + 1) 0).deriv, h, hs, r, ← mode_even_zero, mode]
  have hn : 0 < (4 * t + 2 : ℝ) := by positivity
  have hs' := (Real.sqrt_pos.mpr hn).ne'
  have hN := (normFactor_pos (2 * t)).ne'
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

/-- The exact Appendix A.1 (A3) element, using the Lebesgue integral of the
literal normalized full-line Hermite Gaussians and spatial sign. -/
theorem sign_matrix_A3 (j t : ℕ) :
    (∫ x, mode (2 * j) x * signMultiplier x * mode (2 * t + 1) x) =
      p j * r t / (2 * ((t : ℝ) - j + 1 / 2)) := by
  rw [sign_matrix_boundary, mode_even_zero, mode_odd_deriv_zero]


end C112.Hermite
