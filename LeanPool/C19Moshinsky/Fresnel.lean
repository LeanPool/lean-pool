/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMoshinskyDerivation. Original MIT notice:

MIT License

Copyright (c) 2026 Greg Partin

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The Fresnel kernel selected by the positive-frequency branch -/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology Interval

namespace Moshinsky
noncomputable section

/-- The complex Gaussian parameter for positive native time phase and
nonnegative Fourier damping. -/
def spectralParameter (d t : ℝ) : ℂ := (d : ℂ) - I * (t : ℂ)

/-- Inverse Fourier transform normalization in angular wave number. -/
def angularNormalization : ℂ := (2 * (Real.pi : ℂ))⁻¹

/-- Principal square root convention inherited from the complex Gaussian
integral in Mathlib. -/
def gaussianScale (b : ℂ) : ℂ :=
  angularNormalization * ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)

/-- Multiplying each angular frequency by the quadratic evolution phase
and the Gaussian regulator defines this kernel. -/
def spectralKernel (d t x : ℝ) : ℂ :=
  angularNormalization *
    ∫ k : ℝ, exp (I * (x : ℂ) * (k : ℂ)) *
      exp (- spectralParameter d t * (k : ℂ)^2)

/-- Closed form of the regularized Fourier kernel. -/
def gaussianKernel (b : ℂ) (x : ℝ) : ℂ :=
  gaussianScale b * exp (-(x : ℂ)^2 / (4 * b))

/-- The regularized kernel comes from the Fourier phase integral. -/
theorem spectralKernel_eq_gaussian {d : ℝ} (hd : 0 < d) (t x : ℝ) :
    spectralKernel d t x = gaussianKernel (spectralParameter d t) x := by
  have hb : 0 < (spectralParameter d t).re := by simpa [spectralParameter, mul_re] using hd
  unfold spectralKernel gaussianKernel gaussianScale
  rw [fourierIntegral_gaussian hb (x : ℂ), mul_assoc]

/-- Pure imaginary value reached from positive Fourier damping. -/
def imaginaryParameter (t : ℝ) : ℂ := -I * (t : ℂ)

theorem imaginaryParameter_ne_zero {t : ℝ} (ht : 0 < t) :
    imaginaryParameter t ≠ 0 :=
  mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (ofReal_ne_zero.mpr ht.ne')

theorem reciprocal_imaginaryParameter {t : ℝ} (ht : 0 < t) :
    (imaginaryParameter t)⁻¹ = I / (t : ℂ) := by
  apply inv_eq_of_mul_eq_one_left
  unfold imaginaryParameter
  field_simp [ofReal_ne_zero.mpr ht.ne']
  linear_combination - Complex.I_sq

theorem gaussianScale_continuousAt_imaginary {t : ℝ} (ht : 0 < t) :
    ContinuousAt gaussianScale (imaginaryParameter t) := by
  have hb := imaginaryParameter_ne_zero ht
  have hh : ((Real.pi : ℂ) / imaginaryParameter t).im ≠ 0 := by
    rw [div_eq_mul_inv, reciprocal_imaginaryParameter ht]
    simp [Complex.div_im, Complex.mul_im, Real.pi_ne_zero, ht.ne',
      Complex.normSq_ofReal]
  have hbase : ContinuousAt (fun b : ℂ => (Real.pi : ℂ) / b) (imaginaryParameter t) :=
    continuousAt_const.div continuousAt_id hb
  have hroot := Complex.continuousAt_cpow_const_of_re_pos (Or.inr hh)
    (by norm_num [Complex.div_re, Complex.normSq_ofNat] : 0 < (1 / 2 : ℂ).re)
  exact (hroot.comp hbase).const_mul _

/-- The Fresnel kernel in the time-phase sign used by the centered update. -/
def fresnelKernel (t x : ℝ) : ℂ :=
  gaussianScale (imaginaryParameter t) * exp (-I * ((x^2 / (4 * t) : ℝ) : ℂ))

theorem gaussianKernel_eq_fresnel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    gaussianKernel (imaginaryParameter t) x = fresnelKernel t x := by
  unfold gaussianKernel fresnelKernel
  congr 2
  rw [show (4 : ℂ) * imaginaryParameter t = imaginaryParameter t * 4 by ring,
    ← div_div, div_eq_mul_inv (-(x : ℂ)^2) (imaginaryParameter t),
    reciprocal_imaginaryParameter ht]
  push_cast
  ring

theorem spectralParameter_tendsto (t : ℝ) :
    Tendsto (fun d => spectralParameter d t) (𝓝[>] (0 : ℝ)) (𝓝 (imaginaryParameter t)) := by
  have hc : Continuous (fun d => spectralParameter d t) := by unfold spectralParameter; fun_prop
  have hzero : spectralParameter 0 t = imaginaryParameter t := by
    simp [spectralParameter, imaginaryParameter, neg_mul]
  rw [← hzero]
  exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- The Abel limit of the Fourier fundamental solution is the Fresnel
kernel, with the branch fixed by the Gaussian identity. -/
private theorem spectralKernel_tendsto_fresnel {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Tendsto (fun d => spectralKernel d t x) (𝓝[>] (0 : ℝ)) (𝓝 (fresnelKernel t x)) := by
  have he : ContinuousAt (fun b : ℂ => exp (-(x : ℂ)^2 / (4 * b))) (imaginaryParameter t) :=
    Complex.continuous_exp.continuousAt.comp
      (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
        (mul_ne_zero (by norm_num) (imaginaryParameter_ne_zero ht)))
  have hk : ContinuousAt (fun b => gaussianKernel b x) (imaginaryParameter t) :=
    (gaussianScale_continuousAt_imaginary ht).mul he
  have hc := hk.tendsto.comp (spectralParameter_tendsto t)
  rw [gaussianKernel_eq_fresnel ht] at hc
  refine hc.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  exact (spectralKernel_eq_gaussian (show 0 < d from hd) t x).symm

/-- The initial zero-momentum aperture occupies the finite interval
[-width, 0]. Its observation integral uses the positive coordinate -y. -/
def apertureProfile (t width x : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..width, fresnelKernel t (x+y)

/-- Dimensionless Fresnel profile, with no incoming carrier phase. -/
def fresnelArc (a b : ℝ) : ℂ :=
  ∫ u in a..b, exp (-I * (u : ℂ)^2)

/-- A finite shutter has the two Fresnel endpoints given by its illuminated
edges. Each is measured in the same diffraction length. -/
theorem apertureProfile_eq_fresnelArc {t : ℝ} (ht : 0 < t) (width x : ℝ) :
    apertureProfile t width x =
      gaussianScale (imaginaryParameter t) * (Real.sqrt (4 * t) : ℂ) *
        fresnelArc (x / Real.sqrt (4 * t)) ((x+width) / Real.sqrt (4 * t)) := by
  let ell := Real.sqrt (4 * t)
  have he : 0 < ell := Real.sqrt_pos.2 (by positivity)
  have he2 : ell^2 = 4 * t := Real.sq_sqrt (by positivity)
  have hphase (y : ℝ) : (x+y)^2/(4 * t) = ((y+x)/ell)^2 := by
    rw [div_pow, he2, add_comm y]
  unfold apertureProfile fresnelKernel fresnelArc
  simp_rw [hphase, Complex.ofReal_pow]
  rw [intervalIntegral.integral_const_mul]
  simp_rw [add_div]
  rw [intervalIntegral.integral_comp_div_add (f := fun u : ℝ => exp (-I * (u : ℂ)^2)) he.ne']
  simp only [zero_div, zero_add, Complex.real_smul, mul_assoc]
  rw [add_comm (width / ell) (x / ell)]

end
end Moshinsky
