/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Fresnel
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Finite shutter as the limit of ordinary Fourier integrals -/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Moshinsky
noncomputable section

/-- Angular-frequency weight of a zero-momentum beam occupying [-width, 0].
The sign is fixed by transforming its coordinate -y. -/
def apertureSpectrum (width k : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..width, exp (I * (y : ℂ) * (k : ℂ))

/-- Ordinary convergent Fourier integral of the finite aperture with
Gaussian damping in angular wave number. -/
def dampedAperture (d t width x : ℝ) : ℂ :=
  angularNormalization * ∫ k : ℝ,
    (exp (I * (x : ℂ) * (k : ℂ)) * exp (-spectralParameter d t * (k : ℂ)^2)) *
      apertureSpectrum width k

private theorem norm_character (x k : ℝ) : ‖exp (I * (x : ℂ) * (k : ℂ))‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem norm_gaussian (d t k : ℝ) :
    ‖exp (-spectralParameter d t * (k : ℂ)^2)‖ = Real.exp (-d*k^2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [spectralParameter, pow_two, Complex.mul_re, Complex.mul_im]

/-- Integrating the spectral propagator against the aperture is exactly
the same as propagating the Fourier transform of the illuminated interval. -/
theorem dampedAperture_eq_integral_kernel {d width : ℝ} (hd : 0 < d) (hw : 0 ≤ width)
    (t x : ℝ) :
    dampedAperture d t width x = ∫ y in (0 : ℝ)..width, spectralKernel d t (x+y) := by
  let μ := volume.restrict (Ioc (0 : ℝ) width)
  let f (y k : ℝ) := exp (I * ((x+y : ℝ) : ℂ) * (k : ℂ)) *
    exp (-spectralParameter d t * (k : ℂ)^2)
  have hf : Integrable (Function.uncurry f) (μ.prod volume) := by
    have hm : Continuous (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
    apply ((integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) μ).mul_prod
      (integrable_exp_neg_mul_sq hd)).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      change ‖f z.1 z.2‖ ≤ 1 * _
      unfold f; rw [norm_mul, norm_character, norm_gaussian]
  have hs := integral_integral_swap (μ := μ) (ν := volume) (f := f) hf
  have hsep (y k : ℝ) :
      f y k = (exp (I * (x : ℂ) * (k : ℂ)) * exp (-spectralParameter d t * (k : ℂ)^2)) *
        exp (I * (y : ℂ) * (k : ℂ)) := by
    unfold f
    push_cast
    rw [show I * ((x : ℂ) + (y : ℂ)) * (k : ℂ) =
      I * (x : ℂ) * (k : ℂ) + I * (y : ℂ) * (k : ℂ) by ring, Complex.exp_add]
    ring
  unfold dampedAperture apertureSpectrum spectralKernel
  simp only [intervalIntegral.integral_of_le hw]
  calc
    _ = angularNormalization * (∫ k : ℝ, ∫ y : ℝ, f y k ∂μ) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun k => by
        simp_rw [hsep, integral_const_mul]
        rfl
    _ = angularNormalization * (∫ y : ℝ, (∫ k : ℝ, f y k) ∂μ) := by rw [← hs]
    _ = _ := by rw [integral_const_mul]

private theorem damped_exponent_norm_le_one {d : ℝ} (hd : 0 < d) (t x : ℝ) :
    ‖exp (-(x : ℂ)^2 / (4 * spectralParameter d t))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.div_re]
  have hre : (4 * spectralParameter d t).re = 4*d := by
    simp [spectralParameter, Complex.mul_re, Complex.mul_im]
  rw [hre]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_div, add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg x)) (by positivity)) (Complex.normSq_nonneg _)

/-- The complete finite aperture diffraction profile is obtained as
positive damping vanishes. This limit acts on the propagated amplitude. -/
theorem dampedAperture_tendsto_profile {t width : ℝ} (ht : 0 < t) (hw : 0 ≤ width) (x : ℝ) :
    Tendsto (fun d => dampedAperture d t width x) (𝓝[>] (0 : ℝ))
      (𝓝 (apertureProfile t width x)) := by
  let E (b : ℂ) (y : ℝ) := exp (-((x+y : ℝ) : ℂ)^2 / (4*b))
  have hE : Tendsto (fun d => ∫ y in (0 : ℝ)..width, E (spectralParameter d t) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y in (0 : ℝ)..width, E (imaginaryParameter t) y)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
    · exact Filter.Eventually.of_forall fun d =>
        (show Continuous (E (spectralParameter d t)) by unfold E; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with d hd
      exact Filter.Eventually.of_forall fun y _ =>
        damped_exponent_norm_le_one (show 0 < d from hd) t (x+y)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun y _ =>
        (show ContinuousAt (fun b => E b y) (imaginaryParameter t) from
          Complex.continuous_exp.continuousAt.comp
            (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
              (mul_ne_zero (by norm_num) (imaginaryParameter_ne_zero ht)))).tendsto.comp
                (spectralParameter_tendsto t)
  have hscale := (gaussianScale_continuousAt_imaginary ht).tendsto.comp
    (spectralParameter_tendsto t)
  have hlim := hscale.mul hE
  have hprofile : apertureProfile t width x =
      gaussianScale (imaginaryParameter t) * ∫ y in (0 : ℝ)..width, E (imaginaryParameter t) y := by
    unfold apertureProfile
    simp_rw [← gaussianKernel_eq_fresnel ht, gaussianKernel, E,
      intervalIntegral.integral_const_mul]
  rw [hprofile]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  rw [dampedAperture_eq_integral_kernel (show 0 < d from hd) hw]
  simp_rw [spectralKernel_eq_gaussian (show 0 < d from hd), gaussianKernel, E,
    intervalIntegral.integral_const_mul]
  rfl

end
end Moshinsky
