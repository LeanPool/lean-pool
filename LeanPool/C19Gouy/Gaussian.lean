/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Fresnel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # The Gaussian reference and its principal phase -/

@[expose] public section

namespace Gouy

open Complex MeasureTheory

noncomputable section

/-- Complex angular-spectrum integral with the negative temporal phase of the native root. -/
def gaussianReadout (time : ℝ) : ℂ :=
  ∫ k : ℝ, Complex.exp (-(1 + I * (time : ℂ)) * (k : ℂ) ^ 2)

/-- The Gaussian formula, using the Moshinsky transform at the opposite time sign. -/
theorem gaussianReadout_eq (time : ℝ) :
    gaussianReadout time = ((Real.pi : ℂ) / (1 + I * (time : ℂ))) ^ (1 / 2 : ℂ) := by
  have h := Moshinsky.spectralKernel_eq_gaussian
    (d := 1) (by norm_num) (-time) 0
  have hc : Moshinsky.angularNormalization ≠ 0 := by
    unfold Moshinsky.angularNormalization
    exact inv_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
  apply mul_left_cancel₀ hc
  simpa [Moshinsky.spectralKernel, Moshinsky.gaussianKernel, Moshinsky.gaussianScale,
    Moshinsky.spectralParameter, gaussianReadout] using h

private theorem gaussianParameter_re (time : ℝ) :
    (1 + I * (time : ℂ)).re = 1 := by simp [mul_re]

private theorem gaussianParameter_norm (time : ℝ) :
    ‖(1 + I * (time : ℂ) : ℂ)‖ = Real.sqrt (1 + time ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (1 + I * (time : ℂ))), ← Complex.normSq_eq_norm_sq]
  congr 1
  rw [Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

private theorem gaussianParameter_arg (time : ℝ) :
    (1 + I * (time : ℂ)).arg = Real.arctan time := by
  rw [Complex.arg_of_re_nonneg (by rw [gaussianParameter_re]; norm_num),
    gaussianParameter_norm, Real.arctan_eq_arcsin]
  simp [Complex.mul_im]

private theorem gaussianParameter_ne (time : ℝ) :
    (1 + I * (time : ℂ)) ≠ 0 := fun h => by
  simpa [gaussianParameter_re] using congrArg Complex.re h

/-- The full Gaussian central amplitude has a nonzero reference at every time. -/
theorem gaussianReadout_ne_zero (time : ℝ) : gaussianReadout time ≠ 0 := by
  rw [gaussianReadout_eq, Complex.cpow_def_of_ne_zero
    (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (gaussianParameter_ne time))]
  exact Complex.exp_ne_zero _

/-- The Gaussian phase in the principal argument chart. -/
theorem gaussianReadout_arg (time : ℝ) :
    (gaussianReadout time).arg = -Real.arctan time / 2 := by
  have hin := Real.neg_pi_div_two_lt_arctan time
  have hout : Real.arctan time < Real.pi / 2 := Real.arctan_lt_pi_div_two time
  have hp : 0 < Real.pi := Real.pi_pos
  have harg : ((Real.pi : ℂ) / (1 + I * (time : ℂ))).arg = -Real.arctan time := by
    rw [div_eq_mul_inv, Complex.arg_ofReal_mul hp _, Complex.arg_inv, gaussianParameter_arg,
      ite_eq_right (by linarith : Real.arctan time ≠ Real.pi)]
  rw [gaussianReadout_eq, Complex.cpow_def_of_ne_zero
    (div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (gaussianParameter_ne time)),
    Complex.arg_exp]
  have him : (Complex.log ((Real.pi : ℂ) / (1 + I * (time : ℂ))) * (1 / 2 : ℂ)).im =
      -Real.arctan time / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add, Complex.log_im, harg]
    ring
  rw [him, toIocMod_eq_self]
  constructor <;> linarith

/-- At one spreading time the Gouy angle is minus pi over eight radians. -/
theorem gaussianReadout_one_arg : (gaussianReadout 1).arg = -Real.pi / 8 := by
  rw [gaussianReadout_arg, Real.arctan_one]
  ring

end

end Gouy
