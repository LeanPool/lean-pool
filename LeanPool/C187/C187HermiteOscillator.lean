/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

/-! The scalar oscillator differential equation in C187 Pass B §§2–3. -/

@[expose] public section

noncomputable section

open Polynomial

namespace C187.PassB

private theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_C_mul]
    simp only [Nat.cast_succ, map_add, C_1, hermite_succ n]
    ring

private theorem hermite_differential_equation (n : ℕ) :
    derivative (derivative (hermite n)) = X * derivative (hermite n) - C (n : ℤ) * hermite n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_hermite_succ n, derivative_C_mul, hermite_succ n]
    simp only [Nat.cast_succ]
    ring

/-- The Gaussian factor of a one-dimensional oscillator orbital. -/
def oscillatorGaussian (ω x : ℝ) : ℝ :=
  Real.exp ((-ω / 2) * x ^ 2)

private theorem hasDerivAt_oscillatorGaussian (ω x : ℝ) :
    HasDerivAt (oscillatorGaussian ω) (-ω * x * oscillatorGaussian ω x) x := by
  have h := ((hasDerivAt_id' x).pow 2).const_mul (-ω / 2)
  change HasDerivAt (fun y : ℝ => (-ω / 2) * y ^ 2)
    ((-ω / 2) * ((2 : ℝ) * x ^ (2 - 1) * 1)) x at h
  have he : (-ω / 2) * ((2 : ℝ) * x ^ (2 - 1) * 1) = -ω * x := by
    simp only [show (2 - 1 : ℕ) = 1 by decide, pow_one, mul_one]
    ring
  rw [he] at h
  have hh := h.exp
  change HasDerivAt (oscillatorGaussian ω) (oscillatorGaussian ω x * (-ω * x)) x at hh
  simpa only [mul_comm (oscillatorGaussian ω x)] using hh

private theorem hasDerivAt_scaledPolynomial (a : ℝ) (p : ℤ[X]) (x : ℝ) :
    HasDerivAt (fun y : ℝ => aeval (a * y) p) (a * aeval (a * x) (derivative p)) x := by
  have h := (p.hasDerivAt_aeval (a * x)).comp x ((hasDerivAt_id x).const_mul a)
  change HasDerivAt (fun y : ℝ => aeval (a * y) p)
    (aeval (a * x) (derivative p) * (a * 1)) x at h
  rw [mul_comm a (aeval (a * x) (derivative p))]
  simpa only [mul_one] using h

private theorem firstDeriv_gaussianMul (ω a : ℝ) (p : ℤ[X]) :
    deriv (fun x : ℝ => aeval (a * x) p * oscillatorGaussian ω x) =
      fun x => (a * aeval (a * x) (derivative p) - ω * x * aeval (a * x) p) *
        oscillatorGaussian ω x := by
  funext x
  change deriv ((fun y : ℝ => aeval (a * y) p) * oscillatorGaussian ω) x = _
  rw [((hasDerivAt_scaledPolynomial a p x).mul (hasDerivAt_oscillatorGaussian ω x)).deriv]
  ring

private theorem secondDeriv_gaussianMul (ω a : ℝ) (p : ℤ[X]) (x : ℝ) :
    deriv (deriv (fun x : ℝ => aeval (a * x) p * oscillatorGaussian ω x)) x =
      (a ^ 2 * aeval (a * x) (derivative (derivative p)) -
        2 * ω * x * a * aeval (a * x) (derivative p) +
        (ω ^ 2 * x ^ 2 - ω) * aeval (a * x) p) * oscillatorGaussian ω x := by
  rw [firstDeriv_gaussianMul]
  have hp := hasDerivAt_scaledPolynomial a p x
  have hdp := hasDerivAt_scaledPolynomial a (derivative p) x
  have hx := (hasDerivAt_id x).const_mul ω
  have h := (((hdp.const_mul a).sub (hx.mul hp)).mul (hasDerivAt_oscillatorGaussian ω x)).deriv
  change deriv (((fun y : ℝ => a * aeval (a * y) (derivative p)) -
    (fun y : ℝ => ω * id y) * fun y : ℝ => aeval (a * y) p) * oscillatorGaussian ω) x = _
  rw [h]
  simp only [Pi.sub_apply, Pi.mul_apply, id_eq]
  ring

/-- The probabilists' Hermite orbital at frequency `ω`, before normalization. -/
def hermiteOrbital (ω : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  aeval (Real.sqrt (2 * ω) * x) (hermite n) * oscillatorGaussian ω x

/-- The printed kinetic and potential coefficients give the scalar energy
`(n + 1/2) * ω` for this classical orbital. -/
theorem hermiteOrbital_oscillator (ω : ℝ) (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (hermiteOrbital ω n)) x +
      ω ^ 2 * x ^ 2 / 2 * hermiteOrbital ω n x =
        ((n : ℝ) + 1 / 2) * ω * hermiteOrbital ω n x := by
  let a := Real.sqrt (2 * ω)
  have ha : a ^ 2 = 2 * ω := Real.sq_sqrt (by positivity)
  have hd : aeval (a * x) (derivative (derivative (hermite n))) =
      a * x * aeval (a * x) (derivative (hermite n)) - (n : ℝ) * aeval (a * x) (hermite n) := by
    rw [hermite_differential_equation]
    simp only [map_sub, map_mul, aeval_X, map_natCast]
  change -(1 / 2 : ℝ) *
      deriv (deriv (fun y : ℝ => aeval (a * y) (hermite n) * oscillatorGaussian ω y)) x +
      ω ^ 2 * x ^ 2 / 2 * (aeval (a * x) (hermite n) * oscillatorGaussian ω x) =
      ((n : ℝ) + 1 / 2) * ω * (aeval (a * x) (hermite n) * oscillatorGaussian ω x)
  rw [secondDeriv_gaussianMul, ha, hd]
  ring

/-- Every positive-frequency Hermite orbital is a nonzero function. -/
theorem hermiteOrbital_ne_zero (ω : ℝ) (hω : 0 < ω) (n : ℕ) :
    hermiteOrbital ω n ≠ 0 := by
  let a := Real.sqrt (2 * ω)
  have ha : a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
  intro hz
  apply ((hermite_monic n).map (algebraMap ℤ ℝ)).ne_zero
  apply Polynomial.funext
  intro y
  have h := congrFun hz (y / a)
  have hay : a * (y / a) = y := by field_simp
  change aeval (a * (y / a)) (hermite n) * oscillatorGaussian ω (y / a) = 0 at h
  rw [hay] at h
  have hp := (mul_eq_zero.mp h).resolve_right (Real.exp_ne_zero _)
  simpa only [aeval_def, eval₂_eq_eval_map, eval_zero] using hp


end C187.PassB
