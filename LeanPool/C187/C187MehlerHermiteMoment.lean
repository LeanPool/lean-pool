/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerHermiteStein

/-! Dilation of Hermite moments under the exact Mehler Gaussian. -/

@[expose] public section

open MeasureTheory Polynomial

namespace C187.PassB

noncomputable section

/-- The value of the real Hermite polynomial at a scalar argument. -/
def mehlerHermiteValue (n : ℕ) (z : ℝ) : ℝ := aeval z (hermite n)

private theorem mehlerHermite_derivative (n : ℕ) :
    derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_C_mul]
    simp only [Nat.cast_succ, map_add, C_1, hermite_succ n]
    ring

private def shiftedHermite (c b : ℝ) (n : ℕ) : ℝ[X] :=
  ((hermite n).map (Int.castRingHom ℝ)).comp (C c + C b * X)

private theorem mehler_nat_succ_cast (n : ℕ) : (Int.castRingHom ℝ) ((n : ℤ) + 1) = (n : ℝ) + 1 := by
  change (((n : ℤ) + 1 : ℤ) : ℝ) = _
  norm_cast

private theorem shiftedHermite_eval (c b : ℝ) (n : ℕ) (z : ℝ) :
    (shiftedHermite c b n).eval z = mehlerHermiteValue n (c + b * z) := by
  simp [shiftedHermite, mehlerHermiteValue, eval_map, aeval_def]

/-- The Gaussian integral of a Hermite polynomial evaluated at an affine argument. -/
def mehlerHermiteMoment (c b : ℝ) (n : ℕ) : ℝ :=
  ∫ z : ℝ, mehlerHermiteValue n (c + b * z) * hermiteMehlerGaussian z

theorem integrable_mehlerHermiteMoment (c b : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ => mehlerHermiteValue n (c + b * z) * hermiteMehlerGaussian z) := by
  simpa only [shiftedHermite_eval] using integrable_polynomial_hermiteMehlerGaussian
      (shiftedHermite c b n)

private theorem integrable_weightedMoment (c b : ℝ) (n : ℕ) :
    Integrable (fun z : ℝ => z * mehlerHermiteValue n (c + b * z) * hermiteMehlerGaussian z) := by
  refine (integrable_polynomial_hermiteMehlerGaussian (X * shiftedHermite c b n)).congr ?_
  refine ae_of_all volume fun z => ?_
  change (X * shiftedHermite c b n).eval z * hermiteMehlerGaussian z = _
  rw [eval_mul, eval_X, shiftedHermite_eval]

private theorem mehlerHermiteMoment_weighted (c b : ℝ) (n : ℕ) :
    (∫ z : ℝ, z * mehlerHermiteValue (n + 1) (c + b * z) * hermiteMehlerGaussian z) =
      b * (n + 1 : ℝ) * mehlerHermiteMoment c b n := by
  have hD : (shiftedHermite c b (n + 1)).derivative = C (b * (n + 1 : ℝ)) * shiftedHermite c b
      n := by
    unfold shiftedHermite
    rw [derivative_comp, derivative_map, mehlerHermite_derivative, Polynomial.map_mul, mul_comp]
    simp only [derivative_add, derivative_C, derivative_C_mul, derivative_X, mul_one, zero_add,
      Polynomial.map_C, C_comp, ← mul_assoc, ← C_mul, mehler_nat_succ_cast]
  have h := integral_mul_hermiteMehlerGaussian (shiftedHermite c b (n + 1))
  rw [hD] at h
  simpa only [shiftedHermite_eval, eval_mul, eval_C, mul_assoc, integral_const_mul,
    mehlerHermiteMoment] using h

private theorem mehlerHermiteValue_succ_succ (n : ℕ) (z : ℝ) :
    mehlerHermiteValue (n + 1 + 1) z =
      z * mehlerHermiteValue (n + 1) z - (n + 1 : ℝ) * mehlerHermiteValue n z := by
  simp only [mehlerHermiteValue, hermite_succ (n + 1), mehlerHermite_derivative, map_sub, map_mul,
    aeval_X, aeval_C, algebraMap_int_eq, mehler_nat_succ_cast]

private theorem mehlerHermiteMoment_recurrence (c b : ℝ) (n : ℕ) :
    mehlerHermiteMoment c b (n + 1 + 1) =
      c * mehlerHermiteMoment c b (n + 1) + (b ^ 2 - 1) * (n + 1 : ℝ) * mehlerHermiteMoment c b
          n := by
  have hM (k : ℕ) := integrable_mehlerHermiteMoment c b k
  have hz := integrable_weightedMoment c b (n + 1)
  calc
    mehlerHermiteMoment c b (n + 1 + 1) = ∫ z : ℝ,
        (c * (mehlerHermiteValue (n + 1) (c + b * z) * hermiteMehlerGaussian z) +
          b * (z * mehlerHermiteValue (n + 1) (c + b * z) * hermiteMehlerGaussian z)) -
          (n + 1 : ℝ) * (mehlerHermiteValue n (c + b * z) * hermiteMehlerGaussian z) := by
      apply integral_congr_ae
      refine ae_of_all volume fun z => ?_
      dsimp only
      rw [mehlerHermiteValue_succ_succ]
      ring
    _ = _ := by
      have hF := (hM (n + 1)).const_mul c
      have hG := hz.const_mul b
      have hH := (hM n).const_mul (n + 1 : ℝ)
      refine (integral_sub (hF.add hG) hH).trans ?_
      refine (congrArg (· - _) (integral_add hF hG)).trans ?_
      rw [integral_const_mul, integral_const_mul, integral_const_mul, mehlerHermiteMoment_weighted]
      change c * mehlerHermiteMoment c b (n + 1) + b * (b * (n + 1 : ℝ) * mehlerHermiteMoment c
          b n) -
        (n + 1 : ℝ) * mehlerHermiteMoment c b n = _
      ring

/-- The standardized Gaussian Mehler transition acts on each Hermite polynomial
by its drift to the degree. This uses the exact variance identity. -/
theorem mehlerHermiteMoment_eq {q b : ℝ} (hVar : b ^ 2 + q ^ 2 = 1) (x : ℝ) (n : ℕ) :
    mehlerHermiteMoment (q * x) b n =
      (∫ z : ℝ, hermiteMehlerGaussian z) * q ^ n * mehlerHermiteValue n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [mehlerHermiteMoment, mehlerHermiteValue]
  | one =>
    have hz : (∫ z : ℝ, z * hermiteMehlerGaussian z) = 0 := by
      simpa using integral_mul_hermiteMehlerGaussian (1 : ℝ[X])
    have hir : Integrable hermiteMehlerGaussian := by
      simpa using integrable_polynomial_hermiteMehlerGaussian (1 : ℝ[X])
    have hiz : Integrable (fun z : ℝ => z * hermiteMehlerGaussian z) := by
      simpa using integrable_polynomial_hermiteMehlerGaussian (X : ℝ[X])
    unfold mehlerHermiteMoment
    simp only [mehlerHermiteValue, hermite_one, aeval_X, pow_one, add_mul]
    have he : (∫ z, q * x * hermiteMehlerGaussian z + b * z * hermiteMehlerGaussian z) =
        ∫ z, (q*x) * hermiteMehlerGaussian z + b * (z * hermiteMehlerGaussian z) := by
      apply integral_congr_ae
      exact ae_of_all volume fun _ => by dsimp only; ring
    refine he.trans ((integral_add (hir.const_mul (q*x)) (hiz.const_mul b)).trans ?_)
    rw [integral_const_mul, integral_const_mul, hz]
    ring
  | more n ih ih' =>
    rw [mehlerHermiteMoment_recurrence, ih, ih', mehlerHermiteValue_succ_succ,
      show b ^ 2 - 1 = -q ^ 2 by linarith, show (n + 2) = (n + 1) + 1 by omega]
    simp only [pow_succ]
    ring

end

end C187.PassB


namespace C187.PassB

open MeasureTheory Polynomial

noncomputable section

/-- Unit-variance shifted Hermite expectation is the corresponding pure power. -/
theorem mehlerHermiteMoment_unit_shift (c : ℝ) (k : ℕ) :
    mehlerHermiteMoment c 1 k = (∫ z : ℝ, hermiteMehlerGaussian z) * c ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [mehlerHermiteMoment, mehlerHermiteValue]
  | one =>
    have hgauss : Integrable hermiteMehlerGaussian := by
      simpa using integrable_polynomial_hermiteMehlerGaussian (1 : ℝ[X])
    have hz : Integrable (fun z => z * hermiteMehlerGaussian z) := by
      simpa using integrable_polynomial_hermiteMehlerGaussian (X : ℝ[X])
    have hzero : (∫ z, z * hermiteMehlerGaussian z) = 0 := by
      simpa using integral_mul_hermiteMehlerGaussian (1 : ℝ[X])
    unfold mehlerHermiteMoment
    simp only [mehlerHermiteValue, hermite_one, aeval_X, one_mul, pow_one, add_mul]
    rw [integral_add (hgauss.const_mul c) hz, integral_const_mul, hzero, add_zero, mul_comm]
  | more k ih ih' =>
    rw [mehlerHermiteMoment_recurrence, ih']
    simp only [one_pow, sub_self, zero_mul, add_zero]
    rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
    ring

end

end C187.PassB
