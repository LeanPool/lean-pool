/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.Star.Real

/-! # The real Ornstein–Uhlenbeck transition kernel relative to standard Gaussian measure -/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal
namespace LiYau.OU
noncomputable section

/-- The standard Gaussian reference measure on the real line. -/
def γ := gaussianReal 0 1
instance : IsProbabilityMeasure γ := by unfold γ; infer_instance

/-- The linear contraction of the conditional mean at time t. -/
def a (t : ℝ) := exp (-t)
/-- The variance of the Mehler transition at time t. -/
def v (t : ℝ) := 1 - a t ^ 2
/-- The transition variance as a nonnegative real for the Gaussian measure constructor. -/
def variance (t : ℝ) := (v t).toNNReal

theorem a_pos (t : ℝ) : 0 < a t := exp_pos _
theorem a_lt {t : ℝ} (h : 0 < t) : a t < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr h)
theorem v_pos {t : ℝ} (h : 0 < t) : 0 < v t := by
  unfold v
  nlinarith [a_lt h,a_pos t]
theorem coe_var {t : ℝ} (h : 0 < t) : (variance t : ℝ) = v t :=
  Real.coe_toNNReal _ (v_pos h).le
theorem var_ne {t : ℝ} (h : 0 < t) : variance t ≠ 0 := by
  intro e
  have H := coe_var h
  rw [e,NNReal.coe_zero] at H
  exact (v_pos h).ne H

/-- The logarithm of the Mehler kernel relative to the standard Gaussian measure. -/
def logK (t x y : ℝ) :=
  -(log (v t))/2 + y^2/2 - (y-a t*x)^2/(2*v t)

/-- The Mehler kernel relative to the standard Gaussian measure. -/
def kernel (t x y : ℝ) := exp (logK t x y)
/-- Apply the Ornstein–Uhlenbeck transition kernel to a real function. -/
def P (t : ℝ) (f : ℝ → ℝ) (x : ℝ) := ∫ y, kernel t x y * f y ∂γ

theorem symmetric (t x y : ℝ) (h : 0 < t) : kernel t x y = kernel t y x := by
  unfold kernel logK
  congr 1
  have := v_pos h
  field_simp
  unfold v
  ring

theorem density {t : ℝ} (h : 0 < t) (x y : ℝ) :
    gaussianPDFReal 0 1 y * kernel t x y = gaussianPDFReal (a t*x) (variance t) y := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,coe_var h,sub_zero,kernel,logK]
  have R : exp (log (v t)/2) = √(v t) := by
    rw [← Real.log_sqrt (v_pos h).le,Real.exp_log (Real.sqrt_pos.mpr (v_pos h))]
  rw [sqrt_mul (by positivity : 0 ≤ 2*π),exp_sub,exp_add,
    show -log (v t) / 2 = -(log (v t)/2) by ring,exp_neg,R,
    neg_div,exp_neg,neg_div,exp_neg]
  have := v_pos h
  field_simp

theorem transition {t : ℝ} (h : 0 < t) (x : ℝ) (f : ℝ → ℝ) :
    P t f x = ∫ y, f y ∂gaussianReal (a t*x) (variance t) := by
  unfold P γ
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul (var_ne h)]
  exact integral_congr_ae (ae_of_all _ fun y => by
    simp only [smul_eq_mul,← mul_assoc,density h])

theorem mass {t : ℝ} (h : 0 < t) (x : ℝ) : (∫ y, kernel t x y ∂γ) = 1 := by
  simpa [P] using transition h x (fun _ => 1)
end
end LiYau.OU
