/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Defs.Fredholm
public import LeanPool.KPZDirectedLandscape.Airy.Vertical.GaussianLine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Geometry and absolute integrability of the upward Airy rays

The frozen contour travels from the lower ray to the upper ray through zero
(MQR, Acta edition, footnote 17, and ls:695–701). The cubic is real and negative on
both rays. For a fixed spectral argument the linear term can be absorbed in
a cubic envelope.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem airy_ray_re (u : ℝ) : (airyRay u).re = |u| / 2 := by
  simp [airyRay, Complex.mul_re]

private theorem airy_ray_im (u : ℝ) : (airyRay u).im = Real.sqrt 3 / 2 * u := by
  simp [airyRay, Complex.mul_im]

private theorem airy_sqrt_three_sq : (Real.sqrt 3 : ℝ) ^ 2 = 3 :=
  Real.sq_sqrt (by norm_num)

theorem airy_ray_cubic (u : ℝ) : airyRay u ^ 3 = ((-|u| ^ 3 : ℝ) : ℂ) := by
  have habs : |u| ^ 2 = u ^ 2 := sq_abs u
  have him : (Real.sqrt 3 / 2 * u) ^ 2 = 3 / 4 * |u| ^ 2 := by
    calc
      _ = (Real.sqrt 3) ^ 2 / 4 * u ^ 2 := by ring
      _ = _ := by rw [airy_sqrt_three_sq, habs]
  apply Complex.ext
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, airy_ray_re, airy_ray_im]
    linear_combination -(|u| / 2 + |u| ) * him
  · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_im, airy_ray_re, airy_ray_im]
    linear_combination -(Real.sqrt 3 / 2 * u) * him

theorem airy_ray_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    airyRay u = (1 / 2 + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * (u : ℂ) := by
  rw [airyRay, abs_of_nonneg hu]
  push_cast
  ring

theorem airy_ray_of_nonpos {u : ℝ} (hu : u ≤ 0) :
    airyRay u = (-(1 : ℂ) / 2 + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)) * (u : ℂ) := by
  rw [airyRay, abs_of_nonpos hu]
  push_cast
  ring

theorem airy_ray_tangent_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    airyRayTangent u = 1 / 2 + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  simp [airyRayTangent, not_lt.mpr hu]

theorem airy_ray_tangent_of_neg {u : ℝ} (hu : u < 0) :
    airyRayTangent u = -(1 : ℂ) / 2 + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ) := by
  simp [airyRayTangent, hu]

private theorem airy_ray_tangent_norm (u : ℝ) : ‖airyRayTangent u‖ = 1 := by
  have hnorm (a : ℝ) (ha : a ^ 2 = 1 / 4) :
      ‖(a : ℂ) + Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_mul,
      one_mul, sub_zero, add_zero, zero_add]
    have hs : a * a + Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 1 := by
      nlinarith only [ha, airy_sqrt_three_sq]
    rw [hs, Real.sqrt_one]
  by_cases hu : u < 0
  · rw [airy_ray_tangent_of_neg hu]
    exact_mod_cast hnorm (-1 / 2) (by norm_num)
  · rw [airy_ray_tangent_of_nonneg (le_of_not_gt hu)]
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
      hnorm (1 / 2) (by norm_num)

/-- The exponential times the upward ray tangent, with its contour normalization. -/
noncomputable def airyRayIntegrand (x u : ℝ) : ℂ :=
  Complex.exp (airyRay u ^ 3 / 3 - (x : ℂ) * airyRay u) * airyRayTangent u /
    (2 * (Real.pi : ℂ) * Complex.I)

private theorem airy_ray_exponent_re (x u : ℝ) :
    (airyRay u ^ 3 / 3 - (x : ℂ) * airyRay u).re =
      -|u| ^ 3 / 3 - x * (|u| / 2) := by
  rw [airy_ray_cubic]
  norm_num [← Complex.ofReal_pow, Complex.sub_re, Complex.mul_re, airy_ray_re, Complex.div_re,
    Complex.normSq_apply]

private theorem airy_ray_exp_le (x u : ℝ) :
    Real.exp (-|u| ^ 3 / 3 - x * (|u| / 2)) ≤
      Real.exp (|x| * max 1 (3 * |x|) / 2) * Real.exp (-(1 / 6) * |u| ^ 3) := by
  let r := |u|
  let T := max 1 (3 * |x|)
  have hr : 0 ≤ r := abs_nonneg u
  have hx : 0 ≤ |x| := abs_nonneg x
  have hlin : -x * (r / 2) ≤ |x| * (r / 2) :=
    mul_le_mul_of_nonneg_right (neg_le_abs x) (by positivity)
  have hc : 0 ≤ |x| * T / 2 := by
    have := le_max_left (1 : ℝ) (3 * |x|)
    positivity
  rw [← Real.exp_add, Real.exp_le_exp]
  change -r ^ 3 / 3 - x * (r / 2) ≤ |x| * T / 2 + -(1 / 6) * r ^ 3
  have hcube : 0 ≤ r ^ 3 := pow_nonneg hr _
  rcases le_total r T with h | h
  · have := mul_le_mul_of_nonneg_left h hx
    linarith
  · have hr1 : 1 ≤ r := (le_max_left _ _).trans h
    have hrx : 3 * |x| ≤ r := (le_max_right _ _).trans h
    have hrsq : r ≤ r ^ 2 := by nlinarith only [mul_nonneg hr (sub_nonneg.mpr hr1)]
    have := mul_le_mul_of_nonneg_right (hrx.trans hrsq) hr
    linarith

theorem airy_ray_cubic_exp_integrableOn (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-b * u ^ 3)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 3) (s := 0) (by norm_num) (by norm_num) hb
  have hthree : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  simpa only [Real.rpow_zero, one_mul, hthree, Real.rpow_natCast] using h

private theorem airy_ray_abs_cubic_integrable :
    Integrable (fun u : ℝ ↦ Real.exp (-(1 / 6) * |u| ^ 3)) volume := by
  let f := fun u : ℝ ↦ Real.exp (-(1 / 6) * |u| ^ 3)
  have hp : IntegrableOn f (Ioi 0) := by
    refine (airy_ray_cubic_exp_integrableOn (1 / 6) (by norm_num)).congr_fun ?_ measurableSet_Ioi
    intro u hu
    simp only [f, abs_of_pos (mem_Ioi.mp hu)]
  change Integrable f volume
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  change IntegrableOn (fun u : ℝ ↦ f (-u)) ((fun u : ℝ ↦ -u) ⁻¹' Iio 0)
  simpa only [neg_preimage, neg_Iio, neg_zero, f, abs_neg] using hp

theorem integrable_airyRayIntegrand (x : ℝ) : Integrable (airyRayIntegrand x) volume := by
  have hr : Continuous airyRay := by
    unfold airyRay
    fun_prop
  have ht : Measurable airyRayTangent := by
    unfold airyRayTangent
    exact (measurable_const.piecewise (measurableSet_Iio (a := (0 : ℝ)))
      measurable_const).add measurable_const
  have he : Continuous (fun u : ℝ ↦ Complex.exp (airyRay u ^ 3 / 3 - (x : ℂ) * airyRay u)) := by
    fun_prop
  have hm : Measurable (airyRayIntegrand x) :=
    (he.measurable.mul ht).div_const _
  let C := Real.exp (|x| * max 1 (3 * |x|) / 2)
  refine (airy_ray_abs_cubic_integrable.const_mul (C / (2 * Real.pi))).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [airyRayIntegrand, norm_div, norm_mul, airy_ray_tangent_norm, mul_one, Complex.norm_exp,
    airy_ray_exponent_re, norm_mul, Complex.norm_I, mul_one, norm_mul]
  have hnorm : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [hnorm, Complex.norm_two]
  calc
    _ ≤ (C * Real.exp (-(1 / 6) * |u| ^ 3)) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (airy_ray_exp_le x u) Real.two_pi_pos.le
    _ = _ := by ring

end KPZDirectedLandscape.Airy
