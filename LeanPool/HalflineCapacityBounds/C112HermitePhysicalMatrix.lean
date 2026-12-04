/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112HermiteRecurrence
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Supporting results for the continuum fermionic backflow model. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Polynomial
open scoped Topology

namespace C112.Hermite

/-- The real, recurrence-defined physicists' Hermite polynomial times its Gaussian. -/
def raw (n : ℕ) : ℝ → ℝ :=
  polynomialGaussian 1 (oscillatorPolynomial 1 n)

/-- Full-line normalization in the coordinate x′ of Appendix A.1. -/
def normFactor (n : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ n * (n.factorial : ℝ)) * Real.sqrt (Real.sqrt Real.pi)

/-- The normalized real Hermite mode at index `n`. -/
def mode (n : ℕ) (x : ℝ) : ℝ := raw n x / normFactor n

private lemma normFactor_pos (n : ℕ) : 0 < normFactor n := by
  unfold normFactor
  positivity

private lemma raw_neg (n : ℕ) (x : ℝ) : raw n (-x) = (-1 : ℝ) ^ n * raw n x := by
  have h (n : ℕ) :
      (oscillatorPolynomial 1 n).eval (-x) = (-1 : ℝ) ^ n * (oscillatorPolynomial 1 n).eval x := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      rw [oscillatorPolynomial_succ 1 0]
      simp
    | more n hn hn' =>
      change (oscillatorPolynomial 1 (n + 1 + 1)).eval (-x) = _
      rw [oscillatorPolynomial_succ 1 (n + 1), oscillatorPolynomial_derivative]
      simp only [eval_sub, eval_mul, eval_C, eval_X]
      rw [hn, hn', pow_succ' (-1 : ℝ) (n + 1), pow_succ' (-1 : ℝ) n]
      ring
  unfold raw polynomialGaussian
  rw [h, neg_sq]
  ring

theorem mode_neg (n : ℕ) (x : ℝ) :
    mode n (-x) = (-1 : ℝ) ^ n * mode n x := by
  unfold mode
  rw [raw_neg]
  ring

private lemma mode_even (j : ℕ) (x : ℝ) : mode (2 * j) (-x) = mode (2 * j) x := by
  rw [mode_neg, pow_mul]
  simp

private lemma mode_odd (j : ℕ) (x : ℝ) : mode (2 * j + 1) (-x) = -mode (2 * j + 1) x := by
  rw [mode_neg, pow_succ, pow_mul]
  simp

theorem mode_normalized (n : ℕ) : (∫ x, (mode n x) ^ 2) = 1 := by
  have he : (fun x => mode n |x| ^ 2) = fun x => mode n x ^ 2 := by
    funext x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, mode_neg, mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul]
      simp
  rw [← he, integral_comp_abs (f := fun x => mode n x ^ 2)]
  change 2 * (∫ x in Ioi (0 : ℝ), (raw n x / normFactor n) ^ 2) = 1
  simp_rw [div_pow, div_eq_mul_inv]
  rw [integral_mul_const, show (∫ x in Ioi (0 : ℝ), raw n x ^ 2) =
    (2 : ℝ) ^ n * (n.factorial : ℝ) * Real.sqrt Real.pi / 2 from by
    simpa [raw] using oscillatorGaussian_squared_norm (show (0 : ℝ) < 1 by norm_num) n]
  have hn : 0 < (2 : ℝ) ^ n * (n.factorial : ℝ) := by positivity
  have hpi : 0 < Real.sqrt Real.pi := by positivity
  rw [normFactor, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hpi.le]
  field_simp

private lemma raw_memLp (n : ℕ) : MemLp (raw n) 2 volume :=
  polynomialGaussian_memLp (show (0 : ℝ) < 1 by norm_num) _

private lemma raw_deriv_memLp (n : ℕ) : MemLp (deriv (raw n)) 2 volume :=
  polynomialGaussian_deriv_memLp (show (0 : ℝ) < 1 by norm_num) _

private lemma raw_second_memLp (n : ℕ) : MemLp (deriv (deriv (raw n))) 2 volume := by
  unfold raw
  rw [deriv_polynomialGaussian]
  exact polynomialGaussian_deriv_memLp (show (0 : ℝ) < 1 by norm_num) _

/-- The endpoint term is retained for even/odd pairs in the half-line calculation. -/
private lemma raw_ibp (n m : ℕ) :
    (∫ x in Ioi (0 : ℝ), raw n x * deriv (deriv (raw m)) x) =
      - (raw n 0 * deriv (raw m) 0) -
        (∫ x in Ioi (0 : ℝ), deriv (raw n) x * deriv (raw m) x) := by
  have hq : deriv (raw m) = polynomialGaussian 1
      (gaussianDerivativePolynomial 1 (oscillatorPolynomial 1 m)) := deriv_polynomialGaussian _ _
  have hc : Continuous (raw n * deriv (raw m)) :=
    (polynomialGaussian_continuous _ _).mul (hq ▸ polynomialGaussian_continuous _ _)
  have h0 : Tendsto (raw n * deriv (raw m)) (𝓝[>] (0 : ℝ))
      (𝓝 (raw n 0 * deriv (raw m) 0)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hi : Tendsto (raw n * deriv (raw m)) atTop (𝓝 0) := by
    rw [hq]
    simpa only [mul_zero, raw, Pi.mul_def] using
      (polynomialGaussian_tendsto_zero (show (0 : ℝ) < 1 by norm_num)
        (oscillatorPolynomial 1 n)).mul
      (polynomialGaussian_tendsto_zero (show (0 : ℝ) < 1 by norm_num)
        (gaussianDerivativePolynomial 1 (oscillatorPolynomial 1 m)))
  rw [← zero_sub (raw n 0 * deriv (raw m) 0)]
  exact integral_Ioi_mul_deriv_eq_deriv_mul
    (u := raw n) (v := deriv (raw m)) (u' := deriv (raw n)) (v' := deriv (deriv (raw m)))
    (fun x _ => (hasDerivAt_polynomialGaussian 1 (oscillatorPolynomial 1 n)
      x).differentiableAt.hasDerivAt)
    (fun x _ => by rw [hq]; exact (hasDerivAt_polynomialGaussian 1 _ x).differentiableAt.hasDerivAt)
    (((raw_memLp n).restrict _).integrable_mul ((raw_second_memLp m).restrict _))
    (((raw_deriv_memLp n).restrict _).integrable_mul ((raw_deriv_memLp m).restrict _))
    h0 hi

private lemma raw_wronskian (j t : ℕ) :
    (2 * ((2 * t + 1 : ℝ) - 2 * j)) *
      (∫ x in Ioi (0 : ℝ), raw (2 * j) x * raw (2 * t + 1) x) =
      raw (2 * j) 0 * deriv (raw (2 * t + 1)) 0 := by
  let n := 2 * j
  let m := 2 * t + 1
  have hb := raw_ibp n m
  have hb' := raw_ibp m n
  have h0 : raw m 0 = 0 := oddMode_zero 1 t
  have hd : (∫ x in Ioi (0 : ℝ), deriv (raw m) x * deriv (raw n) x) =
      ∫ x in Ioi (0 : ℝ), deriv (raw n) x * deriv (raw m) x := by
    simp only [mul_comm]
  rw [h0, zero_mul, neg_zero, zero_sub, hd] at hb'
  have he :
      (∫ x in Ioi (0 : ℝ), raw n x * deriv (deriv (raw m)) x -
          raw m x * deriv (deriv (raw n)) x) =
        ∫ x in Ioi (0 : ℝ), (2 * ((n : ℝ) - (m : ℝ))) * (raw n x * raw m x) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have e₁ := polynomialGaussian_oscillator_ode (show (1 : ℝ) ≠ 0 by norm_num) n x
    have e₂ := polynomialGaussian_oscillator_ode (show (1 : ℝ) ≠ 0 by norm_num) m x
    change - (1 : ℝ)⁻¹ * deriv (deriv (raw n)) x + 1 * x ^ 2 * raw n x =
      (2 * (n : ℝ) + 1) * raw n x at e₁
    change - (1 : ℝ)⁻¹ * deriv (deriv (raw m)) x + 1 * x ^ 2 * raw m x =
      (2 * (m : ℝ) + 1) * raw m x at e₂
    norm_num at e₁ e₂
    linear_combination - (raw n x) * e₂ + raw m x * e₁
  have hn : IntegrableOn (fun x => raw n x * deriv (deriv (raw m)) x) (Ioi 0) :=
    ((raw_memLp n).restrict _).integrable_mul ((raw_second_memLp m).restrict _)
  have hm : IntegrableOn (fun x => raw m x * deriv (deriv (raw n)) x) (Ioi 0) :=
    ((raw_memLp m).restrict _).integrable_mul ((raw_second_memLp n).restrict _)
  rw [integral_sub hn hm, hb, hb', integral_const_mul] at he
  push_cast [n, m] at he
  change _ = raw n 0 * deriv (raw m) 0
  linarith only [he]

lemma mode_hasDerivAt (n : ℕ) (x : ℝ) :
    HasDerivAt (mode n) (deriv (raw n) x / normFactor n) x := by
  have h := hasDerivAt_polynomialGaussian 1 (oscillatorPolynomial 1 n) x
  exact h.differentiableAt.hasDerivAt.div_const _

private lemma mode_wronskian (j t : ℕ) :
    (∫ x in Ioi (0 : ℝ), mode (2 * j) x * mode (2 * t + 1) x) =
      mode (2 * j) 0 * deriv (mode (2 * t + 1)) 0 / (2 * ((2 * t + 1 : ℝ) - 2 * j)) := by
  have he : (fun x => mode (2 * j) x * mode (2 * t + 1) x) =
      fun x => (normFactor (2 * j) * normFactor (2 * t + 1))⁻¹ *
        (raw (2 * j) x * raw (2 * t + 1) x) := by
    funext x
    unfold mode
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he, integral_const_mul, (mode_hasDerivAt _ _).deriv, mode]
  have hd : (2 * ((2 * t + 1 : ℝ) - 2 * j)) ≠ 0 := by
    have h : (2 * t + 1 : ℝ) ≠ 2 * j := by
      exact_mod_cast (show 2 * t + 1 ≠ 2 * j by omega)
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)
  have hI : (∫ x in Ioi (0 : ℝ), raw (2 * j) x * raw (2 * t + 1) x) =
      raw (2 * j) 0 * deriv (raw (2 * t + 1)) 0 / (2 * ((2 * t + 1 : ℝ) - 2 * j)) := by
    apply (eq_div_iff hd).mpr
    rw [mul_comm]
    exact raw_wronskian j t
  rw [hI]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The spatial sign multiplier, with value minus one at zero. -/
def signMultiplier (x : ℝ) : ℝ := if 0 < x then 1 else - 1

/-- Matrix element of the actual spatial sign multiplier before evaluation of
the normalized Hermite boundary data. The value assigned at zero is immaterial. -/
theorem sign_matrix_boundary (j t : ℕ) :
    (∫ x, mode (2 * j) x * signMultiplier x * mode (2 * t + 1) x) =
      mode (2 * j) 0 * deriv (mode (2 * t + 1)) 0 / (2 * ((t : ℝ) - j + 1 / 2)) := by
  have he : (fun x => mode (2 * j) x * signMultiplier x * mode (2 * t + 1) x) =
      fun x => mode (2 * j) |x| * mode (2 * t + 1) |x| := by
    funext x
    rcases lt_trichotomy x 0 with hn | hz | hp
    · rw [abs_of_neg hn, mode_even, mode_odd, signMultiplier, ite_eq_right (not_lt.mpr hn.le)]
      ring
    · subst x
      have h := mode_odd t 0
      rw [neg_zero] at h
      have h0 : mode (2 * t + 1) 0 = 0 := by linarith
      simp [h0]
    · rw [abs_of_nonneg hp.le, signMultiplier, ite_eq_left hp, mul_one]
  rw [he, integral_comp_abs (f := fun x => mode (2 * j) x * mode (2 * t + 1) x), mode_wronskian,
    show 2 * ((2 * t + 1 : ℝ) - 2 * j) = (2 * ((t : ℝ) - j + 1 / 2)) * 2 by ring,
      div_mul_eq_div_div]
  ring


end C112.Hermite
