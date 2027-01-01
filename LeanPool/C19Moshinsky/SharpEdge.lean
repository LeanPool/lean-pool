/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Edge
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Removing the finite back edge of the shutter -/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Moshinsky
noncomputable section

private def chirp (b : ℂ) (y : ℝ) : ℂ := exp (-b * (y : ℂ)^2)

private theorem chirp_norm_le_one {b : ℂ} (hb : 0 ≤ b.re) (y : ℝ) :
    ‖chirp b y‖ ≤ 1 := by
  rw [chirp, Complex.norm_exp, Real.exp_le_one_iff]
  simpa [Complex.mul_re, Complex.mul_im, pow_two] using
    (mul_nonneg hb (sq_nonneg y))

private theorem tail_primitive_derivative (b : ℂ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (fun s : ℝ => chirp b s / (s : ℂ))
      (-2*b*chirp b y - chirp b y / (y : ℂ)^2) y := by
  have hc := Complex.ofRealCLM.hasDerivAt (x := y)
  have hg := Complex.hasDerivAt_exp _ |>.comp y ((hc.pow 2).const_mul (-b))
  have hh := hg.div hc (ofReal_ne_zero.mpr hy)
  convert hh using 1
  · rfl
  unfold chirp
  simp only [Complex.ofRealCLM_apply, Pi.pow_apply, Function.comp_apply, ofReal_one]
  norm_num
  field_simp [ofReal_ne_zero.mpr hy]

private theorem integral_inverse_square {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    (∫ y in u..v, (y^2)⁻¹) = u⁻¹-v⁻¹ := by
  have hne : (0 : ℝ) ∉ uIcc u v := by
    rw [uIcc_of_le huv]
    exact fun h => hu.not_ge h.1
  have h := integral_zpow (a := u) (b := v) (n := -2) (Or.inr ⟨by decide, hne⟩)
  norm_num [zpow_neg, zpow_neg_one] at h
  linarith

/-- An oscillatory tail estimate uniform all the way to zero real damping.
It uses an exact integration-by-parts identity and the inverse-square
integral on the positive half-line. -/
theorem fresnel_tail_bound {b : ℂ} (hb : 0 ≤ b.re) (hb0 : b ≠ 0)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ‖∫ y in u..v, exp (-b * (y : ℂ)^2)‖ ≤ (‖b‖ * u)⁻¹ := by
  let g := chirp b
  have hv := hu.trans_le huv
  have hg : Continuous g := by unfold g chirp; fun_prop
  have hx (y : ℝ) (hy : y ∈ uIcc u v) : 0 < y := by
    rw [uIcc_of_le huv] at hy
    exact hu.trans_le hy.1
  have hi : IntervalIntegrable (fun y : ℝ => g y / (y : ℂ)^2) volume u v := by
    apply ContinuousOn.intervalIntegrable
    exact hg.continuousOn.div ((continuous_ofReal.pow 2).continuousOn)
      (fun y hy => pow_ne_zero 2 (ofReal_ne_zero.mpr (hx y hy).ne'))
  have hmain : IntervalIntegrable (fun y => -2*b*g y) volume u v :=
    (continuous_const.mul hg).intervalIntegrable _ _
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy => tail_primitive_derivative b (hx y hy).ne') (hmain.sub hi)
  change (∫ y in u..v, -2*b*g y - g y / (y : ℂ)^2) = g v / (v : ℂ) - g u / (u : ℂ) at hid
  rw [intervalIntegral.integral_sub hmain hi, intervalIntegral.integral_const_mul] at hid
  have hb2 : (-2 : ℂ) * b ≠ 0 := mul_ne_zero (by norm_num) hb0
  have he : (∫ y in u..v, g y) =
      (g v / (v : ℂ) - g u / (u : ℂ) + ∫ y in u..v, g y / (y : ℂ)^2) /
      (-2*b) := by
    apply (eq_div_iff hb2).2
    linear_combination hid
  have hterm (y : ℝ) (hy : 0 < y) : ‖g y / (y : ℂ)‖ ≤ y⁻¹ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, ← one_div]
    exact div_le_div_of_nonneg_right (chirp_norm_le_one hb y) hy.le
  have hle : ‖∫ y in u..v, g y / (y : ℂ)^2‖ ≤ u⁻¹-v⁻¹ := by
    rw [← integral_inverse_square hu huv]
    apply intervalIntegral.norm_integral_le_of_norm_le huv ?_
      ((continuous_pow 2).continuousOn.inv₀ fun y hy =>
        pow_ne_zero 2 (hx y hy).ne').intervalIntegrable
    exact Filter.Eventually.of_forall fun y hy => by
      have hy0 := hu.trans hy.1
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, ← one_div]
      exact div_le_div_of_nonneg_right (chirp_norm_le_one hb y) (sq_nonneg y)
  change ‖∫ y in u..v, g y‖ ≤ _
  rw [he, norm_div]
  have hd : 0 < ‖(-2 : ℂ)*b‖ := norm_pos_iff.mpr hb2
  apply (div_le_iff₀ hd).2
  calc
    _ ≤ ‖g v / (v : ℂ)‖ + ‖g u / (u : ℂ)‖ +
          ‖∫ y in u..v, g y / (y : ℂ)^2‖ :=
      (norm_add_le ..).trans (add_le_add (norm_sub_le ..) le_rfl)
    _ ≤ v⁻¹ + u⁻¹ + (u⁻¹-v⁻¹) := add_le_add (add_le_add (hterm v hv) (hterm u hu)) hle
    _ = _ := by
      rw [norm_mul, show ‖(-2 : ℂ)‖ = 2 by norm_num]
      field_simp [hu.ne', norm_ne_zero_iff.mpr hb0]
      ring

private theorem edge_parameter_real {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (edgeParameter t a).re = a := by
  rw [edgeParameter_eq ht]
  simp [Complex.div_re, Complex.mul_re, Complex.mul_im]

private theorem edge_parameter_lower {t : ℝ} (ht : 0 < t) (a : ℝ) :
    1 / (4 * t) ≤ ‖edgeParameter t a‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm (edgeParameter t a))
  have hpos : 0 < 4 * t := by positivity
  rw [edgeParameter_eq ht]
  have h : ((a : ℂ) + I / (4 * (t : ℂ))).im = 1 / (4 * t) := by
    rw [show (4 : ℂ) * (t : ℂ) = ((4 * t : ℝ) : ℂ) by push_cast; rfl]
    simp [Complex.div_im, Complex.normSq_ofReal]
    field_simp [hpos.ne']
  rw [h, abs_of_nonneg (by positivity)]

private theorem edge_integrand {t : ℝ} (ht : 0 < t) (a y : ℝ) :
    fresnelKernel t y * exp (-(a : ℂ) * (y : ℂ)^2) =
      gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y := by
  rw [← gaussianKernel_eq_fresnel ht, gaussianKernel, mul_assoc, ← Complex.exp_add]
  congr 2
  unfold edgeParameter
  rw [div_eq_mul_inv]
  ring

private theorem edge_finite_tendsto {t : ℝ} (ht : 0 < t) (u : ℝ) :
    Tendsto (fun a => ∫ y in (0 : ℝ)..u, gaussianScale (imaginaryParameter t) *
        chirp (edgeParameter t a) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (apertureProfile t u 0)) := by
  have hc : Continuous fun a : ℝ => ∫ y in (0 : ℝ)..u,
      gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    unfold Function.uncurry chirp edgeParameter
    fun_prop
  have hzero : (∫ y in (0 : ℝ)..u, gaussianScale (imaginaryParameter t) *
        chirp (edgeParameter t 0) y) = apertureProfile t u 0 := by
    unfold apertureProfile
    simp_rw [← edge_integrand ht 0]
    simp
  rw [← hzero]
  exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private theorem edge_tail_uniform {t : ℝ} (ht : 0 < t) {u v a : ℝ}
    (hu : 0 < u) (huv : u ≤ v) (ha : 0 ≤ a) :
    ‖∫ y in u..v, gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y‖ ≤
      (‖gaussianScale (imaginaryParameter t)‖ * (4 * t)) / u := by
  have hβ := edge_parameter_lower ht a
  have hpos : 0 < 1 / (4 * t) := by positivity
  have hne : edgeParameter t a ≠ 0 := norm_pos_iff.mp (hpos.trans_le hβ)
  rw [intervalIntegral.integral_const_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (fresnel_tail_bound (by rwa [edge_parameter_real ht]) hne hu huv) (norm_nonneg _)).trans ?_
  have hb : 0 < ‖edgeParameter t a‖ := norm_pos_iff.mpr hne
  have hn : ‖edgeParameter t a‖⁻¹ ≤ 4 * t :=
    inv_le_of_inv_le₀ (by positivity) (by simpa [one_div] using hβ)
  rw [mul_inv, mul_div_assoc, div_eq_mul_inv, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    (inv_nonneg.mpr hu.le)

private theorem apodizedEdge_finite_error {t u a : ℝ} (ht : 0 < t) (hu : 0 < u) (ha : 0 < a) :
    ‖apodizedEdge t a - (∫ y in (0 : ℝ)..u, gaussianScale (imaginaryParameter t) *
      chirp (edgeParameter t a) y)‖ ≤ (‖gaussianScale (imaginaryParameter t)‖ * (4 * t)) / u := by
  let F (y : ℝ) := gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y
  have hf : Integrable F := (integrable_cexp_neg_mul_sq
    (by rwa [edge_parameter_real ht])).const_mul _
  have hh : Tendsto (fun v : ℝ => ∫ y in (0 : ℝ)..v, F y) atTop (𝓝 (apodizedEdge t a)) := by
    unfold apodizedEdge
    simp_rw [edge_integrand ht]
    exact intervalIntegral_tendsto_integral_Ioi _ hf.integrableOn tendsto_id
  have hnorm := (hh.sub (tendsto_const_nhds (x := ∫ y in (0 : ℝ)..u, F y))).norm
  refine le_of_tendsto hnorm ?_
  filter_upwards [eventually_ge_atTop u] with v hv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (a := 0) (b := u)) (hf.intervalIntegrable (a := u) (b := v)),
    add_sub_cancel_left]
  exact edge_tail_uniform ht hu hv ha.le

private def hardEdgeIntegrand (t y : ℝ) : ℂ :=
  gaussianScale (imaginaryParameter t) * chirp (edgeParameter t 0) y

private theorem hardEdgeIntegrand_continuous (t : ℝ) :
    Continuous (hardEdgeIntegrand t) := by
  unfold hardEdgeIntegrand chirp
  fun_prop

private theorem apertureProfile_eq_hardEdgeIntegral {t w : ℝ} (ht : 0 < t) :
    apertureProfile t w 0 = ∫ y in (0 : ℝ)..w, hardEdgeIntegrand t y := by
  unfold apertureProfile hardEdgeIntegrand
  simp_rw [← edge_integrand ht 0]
  simp

/-- Receding the rear edge of the undamped, unit-amplitude aperture
gives the same edge field as the spatial Abel preparation. -/
theorem aperture_edge_tendsto_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun width : ℝ => apertureProfile t width 0) atTop (𝓝 (edgeLimit t)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  let K := ‖gaussianScale (imaginaryParameter t)‖ * (4 * t)
  let u := 1 + 4*K/η
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hcut : K/u < η / 4 := by
    apply (div_lt_iff₀ hu).2
    dsimp [u]
    field_simp [hη.ne']
    nlinarith
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨a, ha, hfinite, hfull⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    ((Metric.tendsto_nhds.mp (edge_finite_tendsto ht u) _ hη4).and
      (Metric.tendsto_nhds.mp (edgeLimit_amplitude ht) _ hη4))).exists
  rw [dist_eq_norm] at hfinite hfull
  have haerr := apodizedEdge_finite_error ht hu ha
  filter_upwards [eventually_ge_atTop u] with v hv
  rw [dist_eq_norm]
  have htail : ‖apertureProfile t v 0 - apertureProfile t u 0‖ ≤ K/u := by
    rw [apertureProfile_eq_hardEdgeIntegral (t := t) (w := v) ht,
      apertureProfile_eq_hardEdgeIntegral (t := t) (w := u) ht,
      ← intervalIntegral.integral_add_adjacent_intervals
      ((hardEdgeIntegrand_continuous t).intervalIntegrable _ _)
      ((hardEdgeIntegrand_continuous t).intervalIntegrable _ _), add_sub_cancel_left]
    exact edge_tail_uniform ht hu hv le_rfl
  have h1 := norm_sub_le_norm_sub_add_norm_sub (apertureProfile t v 0)
    (apertureProfile t u 0) (edgeLimit t)
  have h2 := norm_sub_le_norm_sub_add_norm_sub (apertureProfile t u 0)
    (∫ y in (0 : ℝ)..u, gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y)
      (edgeLimit t)
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    (∫ y in (0 : ℝ)..u, gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y)
    (apodizedEdge t a) (edgeLimit t)
  rw [norm_sub_rev (apertureProfile t u 0)
    (∫ y in (0 : ℝ)..u, gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y)] at h2
  rw [norm_sub_rev (∫ y in (0 : ℝ)..u,
    gaussianScale (imaginaryParameter t) * chirp (edgeParameter t a) y) (apodizedEdge t a)] at h3
  linarith only [h1, h2, h3, hfinite, hfull, hcut, htail,
    (show ‖apodizedEdge t a - _‖ ≤ K/u from haerr)]

/-- Hard-aperture widening gives the classic edge intensity, for all
positive times, independently of the spatial Abel regulator. -/
theorem aperture_intensity_tendsto_quarter {t : ℝ} (ht : 0 < t) :
    Tendsto (fun width => intensity (apertureProfile t width 0)) atTop (𝓝 (1 / 4)) := by
  rw [← edgeLimit_quarter ht]
  exact ((continuous_norm.pow 2).continuousAt (x := edgeLimit t)).tendsto.comp
    (aperture_edge_tendsto_limit ht)

/-- Quantified error from a rear edge at finite width. The bound follows
by sending the far endpoint to infinity in the uniform tail estimate. -/
theorem aperture_edge_width_error {t width : ℝ} (ht : 0 < t) (hw : 0 < width) :
    ‖apertureProfile t width 0 - edgeLimit t‖ ≤
      (‖gaussianScale (imaginaryParameter t)‖ * (4 * t)) / width := by
  rw [norm_sub_rev]
  refine le_of_tendsto ((aperture_edge_tendsto_limit ht).sub_const _).norm ?_
  filter_upwards [eventually_ge_atTop width] with v hv
  rw [apertureProfile_eq_hardEdgeIntegral (t := t) (w := v) ht,
    apertureProfile_eq_hardEdgeIntegral (t := t) (w := width) ht,
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hardEdgeIntegrand_continuous t).intervalIntegrable _ _)
    ((hardEdgeIntegrand_continuous t).intervalIntegrable _ _), add_sub_cancel_left]
  exact edge_tail_uniform ht hw hv le_rfl

end
end Moshinsky
