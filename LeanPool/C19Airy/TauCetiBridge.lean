/-
Copyright (c) 2027 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from the MIT-licensed upstream repository gpartin/LeanAiryDerivation
at exact revision 4d7c935374fb073deb78da601294351f256fed82.
Preserve the upstream copyright and MIT permission notice.
-/
module

public import LeanPool.C19Airy.WitnessCertificate
public import TauCeti.Analysis.SpecialFunctions.Airy.RealIntegral

/-! # Independent Airy target

The native cubic-phase preparation and its quantitative cutoff estimates were
already proved without a prescribed special function. We identify its symmetric
Fourier limit with TauCeti's independently defined real Airy Ai, using the
improper cosine integral theorem (DLMF 9.5.1). The normalization is fixed by
the two-sided, unnormalized Fourier convention, not fitted to the detector.
The explicit finite-aperture native witness retains its quantitative error.
-/

open Complex MeasureTheory Set Filter intervalIntegral Ehrenfest Stage1Native.SharedAction
open scoped Topology Interval ComplexConjugate

namespace C19Airy
@[expose] public noncomputable section

private theorem target_kernel_continuous (y : ℝ) : Continuous (airyKernel y) := by
  unfold airyKernel phase
  fun_prop

private theorem target_kernel_re (y q : ℝ) :
    (airyKernel y q).re = Real.cos (q^3/3+y*q) := by
  unfold airyKernel phase
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

private theorem target_kernel_neg (y q : ℝ) :
    airyKernel y (-q) = conj (airyKernel y q) := by
  unfold airyKernel
  rw [← phase_neg]
  congr 1
  ring

/-- Pointwise pairing of the positive and negative momentum halves cancels the
imaginary component and leaves precisely twice the cosine integrand. -/
theorem airy_kernel_pair (y q : ℝ) :
    airyKernel y (-q) + airyKernel y q =
      ((2 * Real.cos (q^3/3+y*q) : ℝ) : ℂ) := by
  rw [target_kernel_neg]
  apply Complex.ext
  · simp only [add_re, conj_re, ofReal_re, target_kernel_re]
    ring
  · simp only [add_im, conj_im, ofReal_im]
    ring

/-- The actual symmetric native cutoff has no imaginary part. It is exactly
the unnormalized two-sided cosine integral, including the factor of two. -/
theorem truncatedAiry_cosine (R y : ℝ) :
    truncatedAiry R y =
      ((2 * (∫ q in (0 : ℝ)..R, Real.cos (q^3/3+y*q)) : ℝ) : ℂ) := by
  have hc := target_kernel_continuous y
  unfold truncatedAiry
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (b := 0) (hc.intervalIntegrable (-R) 0) (hc.intervalIntegrable 0 R)]
  have hflip := intervalIntegral.integral_comp_neg (f := airyKernel y)
    (a := (0 : ℝ)) (b := R)
  simp only [neg_zero] at hflip
  rw [← hflip]
  have hneg : IntervalIntegrable (fun q : ℝ => airyKernel y (-q)) volume 0 R :=
    (hc.comp continuous_neg).intervalIntegrable 0 R
  rw [← intervalIntegral.integral_add hneg (hc.intervalIntegrable 0 R)]
  simp_rw [airy_kernel_pair]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

/-- The two limits coincide: the native cutoff limit exists by the independent
native tail estimate; TauCeti gives the limit of the cosine integral. -/
theorem airyProfile_eq_tauCeti (y : ℝ) :
    airyProfile y = ((2 * Real.pi * Real.airyAi y : ℝ) : ℂ) := by
  have h := (TauCeti.airyAi_cos_integral y).comp tendsto_natCast_atTop_atTop
  have h' : Tendsto (fun n : ℕ => 2 * (∫ q in (0 : ℝ)..(n : ℝ), Real.cos (q^3/3+y*q)))
      atTop (𝓝 (2 * (Real.pi * Real.airyAi y))) := tendsto_const_nhds.mul h
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp h'
  apply tendsto_nhds_unique (truncatedAiry_tendsto y)
  convert hc using 1
  · funext n
    exact truncatedAiry_cosine n y
  · congr 1
    ring_nf

/-- The independent Ai argument and normalization also preserve the exact
native cutoff error, rather than using the infinite aperture as an identity
for a finite packet. -/
theorem airyAi_cutoff_error {R y : ℝ} (hR : 0 ≤ R) (hy : 0 < R ^ 2 + y) :
    ‖((2 * Real.pi * Real.airyAi y : ℝ) : ℂ) - truncatedAiry R y‖ ≤
      4/(R^2+y) := by
  rw [← airyProfile_eq_tauCeti]
  exact airyProfile_cutoff_error hR hy

/-- Native cubic phase propagation yields the translated independent Ai
with its actual complex carrier and the explicit moving cutoff error. -/
theorem freeTruncation_tauCeti_error {R t y : ℝ} (ht : 0 ≤ t) (hR : t ≤ R)
    (hy : 0 < (R - t) ^ 2 + y) :
    ‖freeTruncation R t (y+t^2) - phase (2*t^3/3-t*(y+t^2)) *
      ((2 * Real.pi * Real.airyAi y : ℝ) : ℂ)‖ ≤
      8/((R-t)^2+y) := by
  rw [← airyProfile_eq_tauCeti]
  exact freeTruncation_airy_error ht hR hy

theorem airyProfile_norm_tauCeti (y : ℝ) :
    ‖airyProfile y‖ = 2 * Real.pi * |Real.airyAi y| := by
  rw [airyProfile_eq_tauCeti, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- The native nonzero witness transfers to the external target; the
identification is not vacuous and does not require selecting an Ai zero. -/
theorem airyAi_bright_at_origin : (1/2 : ℝ) < 2 * Real.pi * Real.airyAi 0 := by
  have h := airyProfile_bright_at_origin
  rwa [airyProfile_eq_tauCeti, Complex.ofReal_re] at h

/-- Quantitative independent Ai prediction at the same three native ticks,
using the existing certified finite aperture and the actual detector gain. -/
theorem witness_tauCeti_match (j : Fin 3) (i : CubicSite) (hi : i ∈ witnessScan) :
    abs (witnessGain*detector witnessDt witnessPacket (j.val*witnessStride) i -
      2 * Real.pi * |Real.airyAi
        (markerCoordinate 0 witnessScale i - (airyCadence*j.val)^2)|) ≤ 1/16 := by
  have ht : 0 ≤ airyCadence*(j.val : ℝ) := by unfold airyCadence; positivity
  have ht' : airyCadence*(j.val : ℝ) ≤ 8192 := by fin_cases j <;> norm_num [airyCadence]
  have hcut := explicit_cutoff_readout ht ht' (witness_scan_bound i hi)
  rw [airyProfile_norm_tauCeti] at hcut
  have h := abs_sub_le (witnessGain*detector witnessDt witnessPacket (j.val*witnessStride) i)
    ‖freeTruncation 65536 (-(airyCadence*j.val)) (markerCoordinate 0 witnessScale i)‖
    (2 * Real.pi * |Real.airyAi
      (markerCoordinate 0 witnessScale i - (airyCadence*j.val)^2)|)
  linarith [witness_cutoff_match j i hi]

end
end C19Airy
