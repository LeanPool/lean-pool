/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Absolute integrability on positive Airy lines

The real part of the cubic exponent on a vertical line gives a Gaussian envelope
in the real integration parameter.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The upward Airy integrand on the positive line with real part `a`,
including the tangent of the parametrization. -/
noncomputable def airyVerticalIntegrand (a : Ioi (0 : ℝ)) (x t : ℝ) : ℂ :=
  let z : ℂ := (a.val : ℂ) + (t : ℂ) * Complex.I
  Complex.exp (z ^ 3 / 3 - (x : ℂ) * z) / (2 * (Real.pi : ℂ))

/-- The quadratic dependence of the real exponent on the imaginary coordinate. -/
theorem airy_vertical_exponent_re (a x t : ℝ) :
    let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
    (z ^ 3 / 3 - (x : ℂ) * z).re = a ^ 3 / 3 - a * x - a * t ^ 2 := by
  let z : ℂ := (a : ℂ) + (t : ℂ) * Complex.I
  change (z ^ 3 / 3 - (x : ℂ) * z).re = _
  have hre : z.re = a := by simp [z, Complex.mul_re]
  have him : z.im = t := by simp [z, Complex.mul_im]
  have hthree : (3 : ℂ) = ((3 : ℝ) : ℂ) := by norm_cast
  have hdiv : (z ^ 3 / ((3 : ℝ) : ℂ)).re = (z ^ 3).re / 3 :=
    RCLike.div_re_ofReal (K := ℂ)
  rw [Complex.sub_re, hthree, hdiv]
  simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, hre, him]
  ring

private theorem airy_vertical_integrand_norm (a : Ioi (0 : ℝ)) (x t : ℝ) :
    ‖airyVerticalIntegrand a x t‖ =
      (Real.exp (a.val ^ 3 / 3 - a.val * x) / (2 * Real.pi)) *
        Real.exp (-a.val * t ^ 2) := by
  unfold airyVerticalIntegrand
  rw [norm_div, Complex.norm_exp, airy_vertical_exponent_re]
  have hden : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hden, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le, sub_eq_add_neg,
    Real.exp_add, neg_mul]
  ring

theorem integrable_airyVerticalIntegrand (a : Ioi (0 : ℝ)) (x : ℝ) :
    Integrable (airyVerticalIntegrand a x) volume := by
  have hc : Continuous (airyVerticalIntegrand a x) := by
    unfold airyVerticalIntegrand
    fun_prop
  refine (integrable_exp_neg_mul_sq a.property |>.const_mul
    (Real.exp (a.val ^ 3 / 3 - a.val * x) / (2 * Real.pi))).mono'
      hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t ↦ (airy_vertical_integrand_norm a x t).le

end KPZDirectedLandscape.Airy
