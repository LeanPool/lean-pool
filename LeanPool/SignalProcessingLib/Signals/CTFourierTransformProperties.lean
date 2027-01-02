/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.CTFourierTransform
public import LeanPool.SignalProcessingLib.Signals.Symmetry
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# Properties of the Continuous-Time Fourier Transform (Oppenheim §§ 4.3–4.5, Table 4.1)

This module formalizes linearity, time shift, frequency modulation, cosine
amplitude modulation, time reversal, time–frequency scaling, conjugation and
real/even/odd symmetries, time and frequency differentiation, convolution–
multiplication duality, and pointwise multiplication–frequency convolution
duality for the continuous-time Fourier transform.
-/

@[expose] public section

open MeasureTheory Filter Topology Real
open scoped FourierTransform

namespace SignalProcessingLib

/-! ## Linearity, Shifts, Scaling, and Symmetries -/

/-- Linearity (additivity) of the continuous-time Fourier transform. -/
theorem ctFourierTransform_add {x y : CTSignal ℂ}
    (hx : Integrable x) (hy : Integrable y) (ω : ℝ) :
    ctFourierTransform (fun t => x t + y t) ω =
      ctFourierTransform x ω + ctFourierTransform y ω := by
  unfold ctFourierTransform
  have hx' : Integrable (fun t => x t * star (ctTone ω t)) := by
    refine Integrable.mono' hx.norm
      (hx.aestronglyMeasurable.mul (continuous_star_ctTone ω).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, norm_star, ctTone_norm, mul_one]
  have hy' : Integrable (fun t => y t * star (ctTone ω t)) := by
    refine Integrable.mono' hy.norm
      (hy.aestronglyMeasurable.mul (continuous_star_ctTone ω).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_mul, norm_star, ctTone_norm, mul_one]
  have hrew : (fun t => (x t + y t) * star (ctTone ω t)) =
      fun t => x t * star (ctTone ω t) + y t * star (ctTone ω t) := by
    ext t; ring
  rw [hrew, integral_add hx' hy']

/-- Linearity (scalar multiplication) of the continuous-time Fourier transform. -/
theorem ctFourierTransform_smul (c : ℂ) (x : CTSignal ℂ) (ω : ℝ) :
    ctFourierTransform (fun t => c * x t) ω = c * ctFourierTransform x ω := by
  unfold ctFourierTransform
  have hrew : (fun t => (c * x t) * star (ctTone ω t)) =
      fun t => c * (x t * star (ctTone ω t)) := by
    ext t; ring
  rw [hrew, integral_const_mul]

/-- Linearity (subtraction) of the continuous-time Fourier transform. -/
theorem ctFourierTransform_sub {x y : CTSignal ℂ}
    (hx : Integrable x) (hy : Integrable y) (ω : ℝ) :
    ctFourierTransform (fun t => x t - y t) ω =
      ctFourierTransform x ω - ctFourierTransform y ω := by
  have hrew : (fun t => x t - y t) = fun t => x t + (-1 : ℂ) * y t := by
    ext t; simp [sub_eq_add_neg]
  rw [hrew, ctFourierTransform_add hx (hy.const_mul (-1 : ℂ)) ω, ctFourierTransform_smul]
  ring

/-- Time-shift property (Table 4.1): delaying `x` by `t₀` multiplies `X(jω)`
by `e^{-jωt₀}`. -/
theorem ctFourierTransform_shift {x : CTSignal ℂ} (hx : Integrable x) (t₀ ω : ℝ) :
    ctFourierTransform (shift t₀ x) ω = ctTone (-ω) t₀ * ctFourierTransform x ω :=
  ctFreqResponse_shift hx t₀ ω

/-- Frequency-shift (complex modulation) property (Table 4.1):
`ctFourierTransform (fun t => ctTone ω₀ t * x t) ω = ctFourierTransform x (ω - ω₀)`. -/
theorem ctFourierTransform_modulate (x : CTSignal ℂ) (ω₀ ω : ℝ) :
    ctFourierTransform (fun t => ctTone ω₀ t * x t) ω = ctFourierTransform x (ω - ω₀) := by
  unfold ctFourierTransform
  congr 1
  ext t
  have hsplit : ctTone ω₀ t * star (ctTone ω t) = star (ctTone (ω - ω₀) t) := by
    rw [conj_ctTone, conj_ctTone]
    simp only [ctTone, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc ctTone ω₀ t * x t * star (ctTone ω t)
      = x t * (ctTone ω₀ t * star (ctTone ω t)) := by ring
    _ = x t * star (ctTone (ω - ω₀) t) := by rw [hsplit]

/-- Cosine amplitude-modulation property (Oppenheim eq. 4.37):
`x(t) cos(ω₀ t) ↔ ½ (X(j(ω - ω₀)) + X(j(ω + ω₀)))`. -/
theorem ctFourierTransform_cos_modulate {x : CTSignal ℂ} (hx : Integrable x) (ω₀ ω : ℝ) :
    ctFourierTransform (fun t => x t * ((Real.cos (ω₀ * t) : ℝ) : ℂ)) ω =
      (1 / 2 : ℂ) * (ctFourierTransform x (ω - ω₀) + ctFourierTransform x (ω + ω₀)) := by
  have hrew : (fun t => x t * ((Real.cos (ω₀ * t) : ℝ) : ℂ)) =
      fun t => (1 / 2 : ℂ) * (ctTone ω₀ t * x t) +
        (1 / 2 : ℂ) * (ctTone (-ω₀) t * x t) := by
    ext t
    have hcos : ((Real.cos (ω₀ * t) : ℝ) : ℂ) = Complex.cos (ω₀ * t) := by simp
    rw [hcos, Complex.cos]
    simp only [ctTone]
    push_cast
    ring_nf
  have hmod1 : Integrable (fun t => (1 / 2 : ℂ) * (ctTone ω₀ t * x t)) := by
    refine (hx.norm.const_mul ‖(1 / 2 : ℂ)‖).mono'
      ((((continuous_ctTone ω₀).aestronglyMeasurable.mul hx.aestronglyMeasurable)).const_mul _) ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, ctTone_norm, one_mul]
  have hmod2 : Integrable (fun t => (1 / 2 : ℂ) * (ctTone (-ω₀) t * x t)) := by
    refine (hx.norm.const_mul ‖(1 / 2 : ℂ)‖).mono'
      ((((continuous_ctTone (-ω₀)).aestronglyMeasurable.mul
        hx.aestronglyMeasurable)).const_mul _) ?_
    filter_upwards with t
    rw [norm_mul, norm_mul, ctTone_norm, one_mul]
  rw [hrew, ctFourierTransform_add hmod1 hmod2 ω, ctFourierTransform_smul,
    ctFourierTransform_smul, ctFourierTransform_modulate, ctFourierTransform_modulate]
  ring_nf

/-- Time-reversal property (Table 4.1):
`ctFourierTransform (reflect x) ω = ctFourierTransform x (-ω)`. -/
theorem ctFourierTransform_reflect (x : CTSignal ℂ) (ω : ℝ) :
    ctFourierTransform (reflect x) ω = ctFourierTransform x (-ω) := by
  unfold ctFourierTransform reflect
  have hrew : (fun t : ℝ => x (-t) * star (ctTone ω t)) =
      fun t => (fun u : ℝ => x u * star (ctTone (-ω) u)) (-t) := by
    ext t
    congr 1
    rw [conj_ctTone, conj_ctTone]
    simp only [ctTone]
    congr 1
    push_cast
    ring
  rw [hrew, integral_neg_eq_self (fun u : ℝ => x u * star (ctTone (-ω) u))]

/-- Time-and-frequency scaling property (Oppenheim § 4.3.5, Table 4.1):
`x(a t) ↔ (1 / |a|) X(j ω / a)` for any `a ≠ 0`. -/
theorem ctFourierTransform_scale {a : ℝ} (ha : a ≠ 0) (x : CTSignal ℂ) (ω : ℝ) :
    ctFourierTransform (fun t => x (a * t)) ω =
      ((|a|⁻¹ : ℝ) : ℂ) * ctFourierTransform x (ω / a) := by
  unfold ctFourierTransform
  have hrew : (fun t : ℝ => x (a * t) * star (ctTone ω t)) =
      fun t => (fun u : ℝ => x u * star (ctTone (ω / a) u)) (a * t) := by
    ext t
    congr 1
    rw [conj_ctTone, conj_ctTone]
    simp only [ctTone]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha]
  rw [hrew, Measure.integral_comp_mul_left (fun u : ℝ => x u * star (ctTone (ω / a) u)) a,
    Complex.real_smul, abs_inv]

/-- Conjugation property (Table 4.1). -/
theorem ctFourierTransform_conj (x : CTSignal ℂ) (ω : ℝ) :
    ctFourierTransform (fun t => star (x t)) ω = star (ctFourierTransform x (-ω)) := by
  unfold ctFourierTransform
  have heq : (fun t : ℝ => star (x t) * star (ctTone ω t)) =
      fun t => star (x t * star (ctTone (-ω) t)) := by
    ext t
    rw [star_mul, star_star, conj_ctTone, mul_comm]
  rw [heq]
  simp only [Complex.star_def, integral_conj]

/-- Real-valued waveforms have conjugate-symmetric Fourier transforms:
`star (X(-jω)) = X(jω)`. -/
theorem ctFourierTransform_real_conj_symm {x : CTSignal ℂ} (hx : ∀ t, star (x t) = x t) (ω : ℝ) :
    star (ctFourierTransform x (-ω)) = ctFourierTransform x ω := by
  have h := (ctFreqResponse_neg_of_real hx (-ω)).symm
  simpa [ctFourierTransform, ctFreqResponse, neg_neg] using h

/-- Even waveforms have even Fourier transforms: `X(-jω) = X(jω)`. -/
theorem ctFourierTransform_even {x : CTSignal ℂ} (heven : Function.Even x) (ω : ℝ) :
    ctFourierTransform x (-ω) = ctFourierTransform x ω := by
  rw [← ctFourierTransform_reflect x ω]
  congr 1
  exact funext fun t => heven t

/-- Odd waveforms have odd Fourier transforms: `X(-jω) = -X(jω)`. -/
theorem ctFourierTransform_odd {x : CTSignal ℂ} (hodd : Function.Odd x) (ω : ℝ) :
    ctFourierTransform x (-ω) = -ctFourierTransform x ω := by
  have href : reflect x = fun t => (-1 : ℂ) * x t := funext fun t => by simp [reflect, hodd t]
  rw [← ctFourierTransform_reflect x ω, href, ctFourierTransform_smul]
  ring

/-- Real even waveforms have purely real Fourier transforms. -/
theorem ctFourierTransform_real_even_im {x : CTSignal ℂ}
    (hreal : ∀ t, star (x t) = x t) (heven : Function.Even x) (ω : ℝ) :
    (ctFourierTransform x ω).im = 0 := by
  have hsym := ctFourierTransform_real_conj_symm hreal ω
  rw [ctFourierTransform_even heven ω, Complex.star_def, Complex.conj_eq_iff_im] at hsym
  exact hsym

/-- Real odd waveforms have purely imaginary Fourier transforms. -/
theorem ctFourierTransform_real_odd_re {x : CTSignal ℂ}
    (hreal : ∀ t, star (x t) = x t) (hodd : Function.Odd x) (ω : ℝ) :
    (ctFourierTransform x ω).re = 0 := by
  have hsym := ctFourierTransform_real_conj_symm hreal ω
  rw [ctFourierTransform_odd hodd ω, Complex.star_def] at hsym
  have hre := congrArg Complex.re hsym
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-! ## Time and Frequency Differentiation (§ 4.3.4) -/

/-- Time-differentiation property (Table 4.1):
`ctFourierTransform (deriv x) ω = (j ω) * ctFourierTransform x ω`. -/
theorem ctFourierTransform_deriv {x : CTSignal ℂ}
    (hx : Integrable x) (hd : Differentiable ℝ x) (hdx : Integrable (deriv x)) (ω : ℝ) :
    ctFourierTransform (deriv x) ω = ((ω : ℂ) * Complex.I) * ctFourierTransform x ω := by
  rw [ctFourierTransform_eq_fourier, Real.fourier_deriv hx hd hdx]
  dsimp only
  rw [← ctFourierTransform_eq_fourier, smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-- Frequency-differentiation property (Table 4.1): if `x` and `t x(t)` are
integrable, then `X(jω)` is differentiable with derivative
`ctFourierTransform (fun t => -j t x(t)) ω`. -/
theorem hasDerivAt_ctFourierTransform {x : CTSignal ℂ}
    (hx : Integrable x) (htx : Integrable (fun t : ℝ => ‖t‖ * ‖x t‖)) (ω : ℝ) :
    HasDerivAt (ctFourierTransform x)
      (ctFourierTransform (fun t => (-Complex.I * (t : ℂ)) * x t) ω) ω := by
  have hsmul_int : Integrable (fun t : ℝ => t • x t) := by
    refine htx.mono' (continuous_id.aestronglyMeasurable.smul hx.aestronglyMeasurable) ?_
    filter_upwards with t
    rw [norm_smul]
  have hcomp := (Real.hasDerivAt_fourier hx hsmul_int (ω / (2 * Real.pi))).scomp ω
    ((hasDerivAt_id' ω).div_const (2 * Real.pi))
  dsimp only [Function.comp_def] at hcomp
  have heq_fun : (fun u : ℝ => 𝓕 x (u / (2 * Real.pi))) = ctFourierTransform x :=
    funext fun u => (ctFourierTransform_eq_fourier x u).symm
  rw [heq_fun] at hcomp
  convert hcomp using 1
  rw [← ctFourierTransform_eq_fourier]
  unfold ctFourierTransform
  rw [Complex.real_smul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  simp only [smul_eq_mul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]

/-! ## Convolution and Multiplication Duality (§§ 4.4–4.5) -/

/-- Convolution property (Oppenheim § 4.4, eq. 4.53):
`ctFourierTransform (ctConv x h) ω = ctFourierTransform x ω * ctFourierTransform h ω`. -/
theorem ctFourierTransform_ctConv {x h : CTSignal ℂ}
    (hx : Integrable x) (hh : Integrable h) (ω : ℝ) :
    ctFourierTransform (ctConv x h) ω =
      ctFourierTransform x ω * ctFourierTransform h ω :=
  ctFreqResponse_ctConv hx hh ω

/-- Multiplication (modulation) property (Oppenheim § 4.5, eq. 4.65):
the Fourier transform of a pointwise product `x(t) y(t)` equals `(1 / 2π)` times
the frequency-domain convolution of `X` and `Y`. -/
theorem ctFourierTransform_mul {x y : CTSignal ℂ}
    (hx : Integrable x) (hy : Integrable y) (hY : Integrable (ctFourierTransform y))
    (hyc : Continuous y) (ω : ℝ) :
    ctFourierTransform (fun t => x t * y t) ω =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ctConv (ctFourierTransform x) (ctFourierTransform y) ω := by
  have hinv : ∀ t : ℝ, y t =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, ctFourierTransform y u * ctTone u t :=
    fun t => (congrFun (ctFourierInv_ctFourierTransform hyc hy hY) t).symm
  have hrew : (fun t : ℝ => x t * y t * star (ctTone ω t)) =
      fun t => ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ u : ℝ, ctFourierTransform y u * (x t * star (ctTone (ω - u) t)) := by
    ext t
    have hmul_tone : ∀ u : ℝ,
        ctFourierTransform y u * ctTone u t * (x t * star (ctTone ω t)) =
          ctFourierTransform y u * (x t * star (ctTone (ω - u) t)) := by
      intro u
      have ht : ctTone u t * star (ctTone ω t) = star (ctTone (ω - u) t) := by
        rw [conj_ctTone, conj_ctTone]
        simp only [ctTone, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc ctFourierTransform y u * ctTone u t * (x t * star (ctTone ω t))
          = ctFourierTransform y u * (x t * (ctTone u t * star (ctTone ω t))) := by ring
        _ = ctFourierTransform y u * (x t * star (ctTone (ω - u) t)) := by rw [ht]
    calc x t * y t * star (ctTone ω t)
        = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ((∫ u : ℝ, ctFourierTransform y u * ctTone u t) * (x t * star (ctTone ω t))) := by
            rw [hinv t]; ring
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ u : ℝ, ctFourierTransform y u * ctTone u t * (x t * star (ctTone ω t)) := by
            rw [← integral_mul_const]
      _ = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
            ∫ u : ℝ, ctFourierTransform y u * (x t * star (ctTone (ω - u) t)) := by
            congr 1
            exact integral_congr_ae (Filter.Eventually.of_forall hmul_tone)
  have hprod : Integrable
      (fun z : ℝ × ℝ => ctFourierTransform y z.2 * (x z.1 * star (ctTone (ω - z.2) z.1)))
      (volume.prod volume) := by
    have hc_tone : Continuous (fun z : ℝ × ℝ => star (ctTone (ω - z.2) z.1)) := by
      unfold ctTone
      fun_prop
    rw [integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall fun t => ?_, ?_⟩
      · have hc_u : Continuous (fun u : ℝ => star (ctTone (ω - u) t)) := by
          unfold ctTone; fun_prop
        refine (hY.norm.const_mul ‖x t‖).mono'
          (hY.aestronglyMeasurable.mul
            (hc_u.aestronglyMeasurable.const_mul (x t))) ?_
        filter_upwards with u
        rw [norm_mul, norm_mul, norm_star, ctTone_norm, mul_one,
          mul_comm (‖ctFourierTransform y u‖)]
      · have heq :
            (fun t : ℝ =>
                ∫ u : ℝ, ‖ctFourierTransform y u * (x t * star (ctTone (ω - u) t))‖) =
              fun t => ‖x t‖ * ∫ u : ℝ, ‖ctFourierTransform y u‖ := by
          ext t
          have hpt :
              (fun u : ℝ => ‖ctFourierTransform y u * (x t * star (ctTone (ω - u) t))‖) =
                fun u => ‖x t‖ * ‖ctFourierTransform y u‖ := by
            ext u
            rw [norm_mul, norm_mul, norm_star, ctTone_norm, mul_one, mul_comm]
          rw [hpt, integral_const_mul]
        rw [heq]
        exact hx.norm.mul_const _
    · exact (hY.aestronglyMeasurable.comp_snd).mul
        ((hx.aestronglyMeasurable.comp_fst).mul hc_tone.aestronglyMeasurable)
  unfold ctFourierTransform ctConv
  rw [hrew, integral_const_mul, integral_integral_swap
    (f := fun t u => ctFourierTransform y u * (x t * star (ctTone (ω - u) t))) hprod]
  congr 1
  have hinner : (fun u : ℝ => ∫ t : ℝ, ctFourierTransform y u * (x t * star (ctTone (ω - u) t))) =
      fun u => (fun r => (∫ t : ℝ, x t * star (ctTone r t)) *
        (∫ t : ℝ, y t * star (ctTone (ω - r) t))) (ω - u) := by
    ext u
    dsimp only
    rw [integral_const_mul, sub_sub_cancel, mul_comm]
    rfl
  rw [hinner, MeasureTheory.integral_sub_left_eq_self
    (fun r : ℝ => (∫ t : ℝ, x t * star (ctTone r t)) *
      (∫ t : ℝ, y t * star (ctTone (ω - r) t))) volume ω]

end SignalProcessingLib
