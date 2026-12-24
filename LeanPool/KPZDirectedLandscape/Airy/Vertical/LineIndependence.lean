/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.GaussianLine
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Independence of positive Airy lines

Cauchy's rectangle identity compares upward truncations on two positive lines.
The horizontal integrals vanish as the rectangle grows because their real
coordinates stay in a compact interval bounded away from zero.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private noncomputable def airyContourIntegrand (x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z ^ 3 / 3 - (x : ℂ) * z) / (2 * (Real.pi : ℂ) * Complex.I)

private theorem airy_contour_tangent (a : Ioi (0 : ℝ)) (x t : ℝ) :
    Complex.I * airyContourIntegrand x ((a.val : ℂ) + (t : ℂ) * Complex.I) =
      airyVerticalIntegrand a x t := by
  unfold airyContourIntegrand airyVerticalIntegrand
  rw [← mul_div_assoc, mul_comm Complex.I, mul_div_mul_right _ _ Complex.I_ne_zero]

private theorem airy_rectangle_identity (a b : Ioi (0 : ℝ)) (x R : ℝ) :
    (∫ q : ℝ in a.val..b.val, airyContourIntegrand x (q + (-R : ℝ) * Complex.I)) -
      (∫ q : ℝ in a.val..b.val, airyContourIntegrand x (q + R * Complex.I)) +
      (∫ t in -R..R, airyVerticalIntegrand b x t) -
      (∫ t in -R..R, airyVerticalIntegrand a x t) = 0 := by
  have hd : Differentiable ℂ (airyContourIntegrand x) := by
    unfold airyContourIntegrand
    fun_prop
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (airyContourIntegrand x)
    ((a.val : ℂ) + ((-R : ℝ) : ℂ) * Complex.I)
    ((b.val : ℂ) + (R : ℂ) * Complex.I) hd.differentiableOn
  simpa [Complex.mul_re, Complex.mul_im, Algebra.smul_def,
    ← intervalIntegral.integral_const_mul, airy_contour_tangent] using h

private theorem airy_truncation_tendsto (a : Ioi (0 : ℝ)) (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ t in -R..R, airyVerticalIntegrand a x t)
      atTop (𝓝 (∫ t, airyVerticalIntegrand a x t)) := by
  let f := airyVerticalIntegrand a x
  have hf : Integrable f volume := integrable_airyVerticalIntegrand a x
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t, (Ioc (-R) R).indicator f t)
      atTop (𝓝 (∫ t, f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    · exact Eventually.of_forall fun R ↦
        hf.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact Eventually.of_forall fun R ↦ Eventually.of_forall fun t ↦ by
        by_cases ht : t ∈ Ioc (-R) R
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht, norm_zero]
          exact norm_nonneg _
    · exact hf.norm
    · apply Eventually.of_forall
      intro t
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max (1 - t) t)] with R hR
      rw [indicator_of_mem]
      exact ⟨by linarith [le_trans (le_max_left (1 - t) t) hR],
        le_trans (le_max_right (1 - t) t) hR⟩
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (by linarith)]

private theorem airy_connector_norm_le (a b : Ioi (0 : ℝ)) (hab : a.val ≤ b.val)
    (x t : ℝ) :
    ‖∫ q : ℝ in a.val..b.val, airyContourIntegrand x (q + t * Complex.I)‖ ≤
      Real.exp (b.val ^ 3 / 3 + b.val * |x| - a.val * t ^ 2) /
        (2 * Real.pi) * |b.val - a.val| := by
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro q hq
  rw [uIoc_of_le hab] at hq
  have hqpos : 0 ≤ q := a.property.le.trans hq.1.le
  have hcub : q ^ 3 ≤ b.val ^ 3 := pow_le_pow_left₀ hqpos hq.2 3
  have hx : -(q * x) ≤ b.val * |x| := calc
    -(q * x) = q * (-x) := by ring
    _ ≤ q * |x| := mul_le_mul_of_nonneg_left (neg_le_abs x) hqpos
    _ ≤ b.val * |x| := mul_le_mul_of_nonneg_right hq.2 (abs_nonneg x)
  have ht := mul_le_mul_of_nonneg_right hq.1.le (sq_nonneg t)
  unfold airyContourIntegrand
  rw [norm_div, Complex.norm_exp, airy_vertical_exponent_re, norm_mul, Complex.norm_I, mul_one]
  have hden : 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hden, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) Real.two_pi_pos.le

private theorem airy_connector_tendsto (a b : Ioi (0 : ℝ)) (hab : a.val ≤ b.val)
    (x : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ q : ℝ in a.val..b.val,
      airyContourIntegrand x (q + R * Complex.I)) atTop (𝓝 0) ∧
    Tendsto (fun R : ℝ ↦ ∫ q : ℝ in a.val..b.val,
      airyContourIntegrand x (q + (-R : ℝ) * Complex.I)) atTop (𝓝 0) := by
  let C : ℝ := b.val ^ 3 / 3 + b.val * |x|
  have hsq : Tendsto (fun R : ℝ ↦ a.val * R ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop a.property
  have hexp : Tendsto (fun R : ℝ ↦ Real.exp (C - a.val * R ^ 2)) atTop (𝓝 0) := by
    apply Real.tendsto_exp_atBot.comp
    refine tendsto_atBot.2 fun M ↦ ?_
    filter_upwards [hsq.eventually_ge_atTop (C - M)] with R hR
    linarith
  have hbound : Tendsto (fun R : ℝ ↦
      Real.exp (C - a.val * R ^ 2) / (2 * Real.pi) * |b.val - a.val|) atTop (𝓝 0) := by
    simpa only [zero_div, zero_mul] using
      (hexp.div_const (2 * Real.pi)).mul_const |b.val - a.val|
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (airy_connector_norm_le a b hab x) hbound
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun R ↦ ?_) hbound
    simpa only [neg_sq] using airy_connector_norm_le a b hab x (-R)

private theorem airy_line_eq_of_le (a b : Ioi (0 : ℝ)) (hab : a.val ≤ b.val) (x : ℝ) :
    (∫ t, airyVerticalIntegrand a x t) = ∫ t, airyVerticalIntegrand b x t := by
  obtain ⟨hupper, hlower⟩ := airy_connector_tendsto a b hab x
  have hlim := ((hlower.sub hupper).add (airy_truncation_tendsto b x)).sub
    (airy_truncation_tendsto a x)
  have hzero := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr (fun R ↦ (airy_rectangle_identity a b x R).symm))
  exact (sub_eq_zero.mp (by simpa only [sub_self, zero_add] using hzero)).symm

/-- Two positive vertical lines give the same upward Airy integral. -/
theorem airy_vertical_integral_eq (a b : Ioi (0 : ℝ)) (x : ℝ) :
    (∫ t, airyVerticalIntegrand a x t) = ∫ t, airyVerticalIntegrand b x t := by
  rcases lt_trichotomy a.val b.val with hab | hab | hab
  · exact airy_line_eq_of_le a b hab.le x
  · rw [show a = b from Subtype.ext hab]
  · exact (airy_line_eq_of_le b a hab.le x).symm

end KPZDirectedLandscape.Airy
