/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.TASEP.Pack.Wedge
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Absolute integrability of the finite MQR Airy contours

The negative cubic on the rays absorbs the lower powers. On a vertical
line the real part is a quadratic with coefficient `-(r * d + x)`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- Entire contour integrand before multiplication by the tangent. -/
noncomputable def mqrContour (r : TASEP.Positive) (x z v : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((r.val : ℂ) * w ^ 3 / 3 + (x : ℂ) * w ^ 2 +
    ((z - v : ℝ) : ℂ) * w) / (2 * Real.pi * Complex.I)

/-- The upward vertical MQR integrand at real part `d`. -/
noncomputable def mqrVerticalIntegrand (r : TASEP.Positive) (x z v d t : ℝ) : ℂ :=
  mqrContour r x z v ((d : ℂ) + (t : ℂ) * Complex.I) * Complex.I

theorem mqrContour_norm (r : TASEP.Positive) (x z v w : ℝ) (t : ℝ) :
    ‖mqrContour r x z v ((w : ℂ) + (t : ℂ) * Complex.I)‖ =
      Real.exp (r.val * w ^ 3 / 3 + x * w ^ 2 + (z - v) * w -
        (r.val * w + x) * t ^ 2) / (2 * Real.pi) := by
  let a : ℂ := (w : ℂ) + (t : ℂ) * Complex.I
  have hre : a.re = w := by simp [a, Complex.mul_re]
  have him : a.im = t := by simp [a, Complex.mul_im]
  have hden : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  unfold mqrContour
  change ‖Complex.exp (_ * a ^ 3 / 3 + _ * a ^ 2 + _ * a) / _‖ = _
  rw [norm_div, Complex.norm_exp, norm_mul, Complex.norm_I, mul_one, hden,
    Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  congr 2
  rw [show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_cast]
  have hdiv (b : ℂ) : (b / ((3 : ℝ) : ℂ)).re = b.re / 3 := RCLike.div_re_ofReal (K := ℂ)
  simp only [Complex.add_re, hdiv, pow_succ, pow_zero, one_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hre, him,
    zero_mul, sub_zero]
  ring

theorem mqrAiryIntegrand_eq_contour (r : TASEP.Positive) (x z v t : ℝ) :
    airyIntegrand r x z v t = mqrContour r x z v (airyRay t) * airyRayTangent t := by
  unfold airyIntegrand mqrContour
  push_cast
  ring

private theorem mqrRayTangent_norm (t : ℝ) : ‖airyRayTangent t‖ = 1 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold airyRayTangent
  split_ifs <;>
    rw [Complex.norm_def, Complex.normSq_apply] <;>
    have hh : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by nlinarith only [hs]
  all_goals
    simp [Complex.mul_re, Complex.mul_im, hh]
    norm_num

private theorem mqrRay_norm (r : TASEP.Positive) (x z v t : ℝ) :
    ‖airyIntegrand r x z v t‖ =
      Real.exp (-r.val / 3 * |t| ^ 3 - x / 2 * |t| ^ 2 +
        (z - v) / 2 * |t|) / (2 * Real.pi) := by
  rw [mqrAiryIntegrand_eq_contour, norm_mul, mqrRayTangent_norm, mul_one]
  rw [show airyRay t = ((|t| / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 * t : ℝ) : ℂ) *
      Complex.I by rw [airyRay, mul_comm Complex.I]]
  rw [mqrContour_norm]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 3 / 2 * t) ^ 2 = 3 / 4 * |t| ^ 2 := by
    rw [mul_pow, div_pow, hs, sq_abs]
    norm_num
  rw [ht]
  congr 2
  ring

/-- Joint measurability in the starting height and contour parameter. -/
theorem measurable_mqrAiryIntegrand (r : TASEP.Positive) (x v : ℝ) :
    Measurable (fun p : ℝ × ℝ => airyIntegrand r x p.1 v p.2) := by
  have hr : Continuous airyRay := by unfold airyRay; fun_prop
  have ht : Measurable airyRayTangent := by
    unfold airyRayTangent
    exact (measurable_const.piecewise (measurableSet_Iio (a := (0 : ℝ)))
      measurable_const).add measurable_const
  simp only [mqrAiryIntegrand_eq_contour]
  refine Measurable.mul ?_ (ht.comp measurable_snd)
  unfold mqrContour
  fun_prop

theorem integrable_mqr_airyIntegrand (r : TASEP.Positive) (x z v : ℝ) :
    Integrable (airyIntegrand r x z v) := by
  let b := |x / 2| + |(z - v) / 2| + 1
  let T := max 1 (3 * b / r.val)
  let C := Real.exp (b * (T ^ 2 + T)) / (2 * Real.pi)
  have hr : 0 < r.val := r.property
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hT : 1 ≤ T := le_max_left _ _
  refine ((integrable_exp_neg_mul_sq zero_lt_one).const_mul C).mono'
    ((measurable_mqrAiryIntegrand r x v).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [mqrRay_norm]
  change _ ≤ (Real.exp (b * (T ^ 2 + T)) / (2 * Real.pi)) * Real.exp (-1 * t ^ 2)
  have he : Real.exp (b * (T ^ 2 + T)) / (2 * Real.pi) * Real.exp (-1 * t ^ 2) =
      Real.exp (b * (T ^ 2 + T) + -1 * t ^ 2) / (2 * Real.pi) := by
    rw [Real.exp_add]
    ring
  rw [he, ← sq_abs t]
  apply div_le_div_of_nonneg_right _ Real.two_pi_pos.le
  apply Real.exp_le_exp.mpr
  let q := |t|
  change -r.val / 3 * q ^ 3 - x / 2 * q ^ 2 + (z - v) / 2 * q ≤
    b * (T ^ 2 + T) + -1 * q ^ 2
  have hq : 0 ≤ q := abs_nonneg _
  have hx : -(x / 2) ≤ |x / 2| := neg_le_abs _
  have hz : (z - v) / 2 ≤ |(z - v) / 2| := le_abs_self _
  have hbound₁ := mul_le_mul_of_nonneg_right hx (sq_nonneg q)
  have hbound₂ := mul_le_mul_of_nonneg_right hz hq
  have hc : 0 ≤ r.val / 3 * q ^ 3 := by positivity
  rcases le_total q T with h | h
  · have hs := pow_le_pow_left₀ hq h 2
    have hsum := mul_le_mul_of_nonneg_left (add_le_add hs h) hb
    have haux := mul_nonneg (abs_nonneg (x / 2)) hq
    have haux' := mul_nonneg (abs_nonneg ((z - v) / 2)) (sq_nonneg q)
    dsimp [b] at hsum
    linarith
  · have hq1 := hT.trans h
    have hsq : q ≤ q ^ 2 := by nlinarith only [mul_nonneg hq (sub_nonneg.mpr hq1)]
    have hlin := mul_le_mul_of_nonneg_left hsq (abs_nonneg ((z - v) / 2))
    have hT' : 3 * b / r.val ≤ q := (le_max_right _ _).trans h
    have hcoeff : b ≤ r.val / 3 * q := by
      have hh := (div_le_iff₀ hr).mp hT'
      linarith
    have hlarge := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg q)
    have hconstant : 0 ≤ b * (T ^ 2 + T) := by positivity
    dsimp [b] at hlarge
    linarith

theorem norm_mqrVerticalIntegrand (r : TASEP.Positive) (x z v d t : ℝ) :
    ‖mqrVerticalIntegrand r x z v d t‖ =
      Real.exp (r.val * d ^ 3 / 3 + x * d ^ 2 + (z - v) * d) /
        (2 * Real.pi) * Real.exp (-(r.val * d + x) * t ^ 2) := by
  rw [mqrVerticalIntegrand, norm_mul, Complex.norm_I, mul_one, mqrContour_norm,
    sub_eq_add_neg, Real.exp_add]
  ring_nf

theorem integrable_mqrVerticalIntegrand (r : TASEP.Positive) (x z v d : ℝ)
    (hd : 0 < r.val * d + x) : Integrable (mqrVerticalIntegrand r x z v d) := by
  have hc : Continuous (mqrVerticalIntegrand r x z v d) := by
    unfold mqrVerticalIntegrand mqrContour
    fun_prop
  exact ((integrable_exp_neg_mul_sq hd).const_mul
    (Real.exp (r.val * d ^ 3 / 3 + x * d ^ 2 + (z - v) * d) /
      (2 * Real.pi))).mono' hc.aestronglyMeasurable
        (Eventually.of_forall fun t => (norm_mqrVerticalIntegrand r x z v d t).le)

/-- The free factor is measurable in the starting height. -/
theorem measurable_mqrAiryKernel (r : TASEP.Positive) (x v : ℝ) :
    Measurable (fun z => airyKernel r x z v) := by
  exact Complex.continuous_re.measurable.comp
    (measurable_mqrAiryIntegrand r x v).stronglyMeasurable.integral_prod_right'.measurable

end KPZDirectedLandscape.KPZFixedPoint
