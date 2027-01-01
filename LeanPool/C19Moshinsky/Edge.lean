/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.Aperture

/-! # Quarter intensity at the edge of a half-line shutter -/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Moshinsky
noncomputable section

/-- The spatial Abel regulator weights the incident half-line by
exp(-a y²). It is distinct from the earlier wave-number regulator. -/
def edgeParameter (t a : ℝ) : ℂ := (a : ℂ) + (4 * imaginaryParameter t)⁻¹

/-- Field amplitude at the edge for the spatially apodized half-line. -/
def apodizedEdge (t a : ℝ) : ℂ :=
  ∫ y : ℝ in Ioi 0, fresnelKernel t y * exp (-(a : ℂ) * (y : ℂ)^2)

/-- The limiting edge amplitude given by the half-line Gaussian branch. -/
def edgeLimit (t : ℝ) : ℂ :=
  gaussianScale (imaginaryParameter t) *
    (((Real.pi : ℂ) / edgeParameter t 0) ^ (1 / 2 : ℂ) / 2)

theorem edgeParameter_eq {t : ℝ} (ht : 0 < t) (a : ℝ) :
    edgeParameter t a = (a : ℂ) + I / (4 * (t : ℂ)) := by
  unfold edgeParameter
  rw [mul_inv_rev, reciprocal_imaginaryParameter ht]
  field_simp [ofReal_ne_zero.mpr ht.ne']

/-- Damping a flat incident half-line gives one half of the corresponding
complex Gaussian integral at the observation edge. -/
theorem apodizedEdge_eq_gaussian {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    apodizedEdge t a =
      gaussianScale (imaginaryParameter t) * (((Real.pi : ℂ) / edgeParameter t a) ^
        (1 / 2 : ℂ) / 2) := by
  have hb : 0 < (edgeParameter t a).re := by
    rw [edgeParameter_eq ht]
    simpa [Complex.div_re, Complex.mul_re, Complex.mul_im] using ha
  have hprod (y : ℝ) : fresnelKernel t y * exp (-(a : ℂ) * (y : ℂ)^2) =
      gaussianScale (imaginaryParameter t) * exp (-edgeParameter t a * (y : ℂ)^2) := by
    rw [← gaussianKernel_eq_fresnel ht, gaussianKernel, mul_assoc, ← Complex.exp_add]
    congr 2
    unfold edgeParameter
    rw [div_eq_mul_inv]
    ring
  unfold apodizedEdge
  simp_rw [hprod, integral_const_mul, integral_gaussian_complex_Ioi hb]

theorem edgeParameter_zero_im {t : ℝ} (ht : 0 < t) :
    (edgeParameter t 0).im ≠ 0 := by
  rw [edgeParameter_eq ht]
  simp [Complex.div_im, Complex.normSq_ofReal, Complex.mul_re, Complex.mul_im, ht.ne']

theorem edgeLimit_amplitude {t : ℝ} (ht : 0 < t) :
    Tendsto (apodizedEdge t) (𝓝[>] (0 : ℝ)) (𝓝 (edgeLimit t)) := by
  have hn : edgeParameter t 0 ≠ 0 := fun h =>
    edgeParameter_zero_im ht (by rw [h, zero_im])
  have hs : ContinuousAt (fun a => edgeParameter t a) 0 := by unfold edgeParameter; fun_prop
  have hb : ContinuousAt (fun a => (Real.pi : ℂ) / edgeParameter t a) 0 :=
    continuousAt_const.div hs hn
  have hi : ((Real.pi : ℂ) / edgeParameter t 0).im ≠ 0 := by
    rw [Complex.div_im]
    simpa [Real.pi_ne_zero, Complex.normSq_eq_zero.not.mpr hn] using edgeParameter_zero_im ht
  have hc : ContinuousAt (fun z : ℂ => z ^ (1 / 2 : ℂ))
      ((Real.pi : ℂ) / edgeParameter t 0) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inr hi)
    (by norm_num [Complex.div_re, Complex.normSq_ofNat] : 0 < (1 / 2 : ℂ).re)
  have hm : ContinuousAt (fun a : ℝ => ((Real.pi : ℂ) / edgeParameter t a) ^ (1 / 2 : ℂ)) 0 :=
    hc.comp (f := fun a : ℝ => (Real.pi : ℂ) / edgeParameter t a) (x := 0) hb
  have hlim := ((hm.div_const (2 : ℂ)).const_mul
    (gaussianScale (imaginaryParameter t))).tendsto.mono_left
      (show 𝓝[>] (0 : ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (apodizedEdge_eq_gaussian ht (show 0 < a from ha)).symm

private theorem norm_half_cpow (z : ℂ) : ‖z ^ (1 / 2 : ℂ)‖^2 = ‖z‖ := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg z)]

/-- Relative intensity, in units of the unit-amplitude incident beam. -/
def intensity (z : ℂ) : ℝ := ‖z‖^2

/-- The half-line shutter has exactly one quarter of the incident
intensity at the edge in the spatial Abel limit, at every positive time. -/
theorem edgeLimit_quarter {t : ℝ} (ht : 0 < t) : intensity (edgeLimit t) = 1 / 4 := by
  have hπ := Real.pi_pos
  have hb := imaginaryParameter_ne_zero ht
  have hp : ‖imaginaryParameter t‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hp4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have hp2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  unfold intensity edgeLimit gaussianScale angularNormalization
  rw [norm_mul, norm_mul, norm_div]
  simp_rw [mul_pow, div_pow, norm_half_cpow, norm_inv, norm_mul, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hπ, hp2]
  have h0 : edgeParameter t 0 = (4 * imaginaryParameter t)⁻¹ := by simp [edgeParameter]
  rw [h0, norm_inv, norm_mul, hp4]
  field_simp [hπ.ne', hp]
  norm_num

private theorem apodizedEdge_intensity_tendsto_quarter {t : ℝ} (ht : 0 < t) :
    Tendsto (fun a => intensity (apodizedEdge t a)) (𝓝[>] (0 : ℝ)) (𝓝 (1 / 4)) := by
  rw [← edgeLimit_quarter ht]
  exact ((continuous_norm.pow 2).continuousAt (x := edgeLimit t)).tendsto.comp
    (edgeLimit_amplitude ht)

end
end Moshinsky
