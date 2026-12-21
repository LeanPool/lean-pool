/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryModeLimit
public import Mathlib.Analysis.Fourier.Inversion

/-! # The vertical Airy contour -/

@[expose] public section

namespace PathLaws
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate FourierTransform

/-- The vertical contour integrand at opposite parameters is conjugate, as in
`airyContour_exponential_integrable`. -/
private theorem airyContour_exponential_neg (u s : ℝ) :
    Complex.exp ((1 + ((-s : ℝ) : ℂ)*Complex.I)^3/3 -
      (u : ℂ)*(1 + ((-s : ℝ) : ℂ)*Complex.I)) =
    starRingEnd ℂ (Complex.exp ((1 + (s : ℂ)*Complex.I)^3/3 -
      (u : ℂ)*(1 + (s : ℂ)*Complex.I))) := by
  -- Conjugation sends the contour parameter to its negative.
  rw [← Complex.exp_conj]
  congr 1
  simp [map_ofNat]

/-- The complex vertical contour integral is real, by `airyContour_exponential_neg`
and invariance of Lebesgue measure under negation. -/
private theorem airyContour_exponential_integral_im (u : ℝ) :
    (∫ s : ℝ, Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).im = 0 := by
  -- Conjugate the integral and substitute the negative contour parameter.
  apply Complex.conj_eq_iff_im.mp
  rw [← integral_conj]
  simp_rw [← airyContour_exponential_neg]
  exact integral_neg_eq_self (fun s : ℝ => Complex.exp
    ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))) volume

/-- The vertical contour integral is a positive exponential factor times the
Fourier transform from `MeasureTheory.Integrable.fourierInv_fourier_eq`. -/
private theorem airyContour_exponential_fourier (u : ℝ) :
    (∫ s : ℝ, Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))) =
    Complex.exp (-(u : ℂ)) * 𝓕 (fun s : ℝ =>
      Complex.exp ((1 + (s : ℂ)*Complex.I)^3/3)) (u / (2 * Real.pi)) := by
  -- Factor the phase into its real displacement and Fourier oscillation.
  rw [Real.fourier_eq', ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [smul_eq_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp; ring

/-- The real vertical contour is integrable and nonzero at some parameter, by
`airyContour_integrable` and Fourier inversion
`MeasureTheory.Integrable.fourierInv_fourier_eq`. -/
theorem airyContour_nonzero :
    (∀ u : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re)) ∧
    (∃ u : ℝ, (2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re ≠ 0) := by
  -- The accepted Gaussian estimate supplies contour integrability.
  refine ⟨airyContour_integrable, ?_⟩
  -- If every real contour vanished, its complex integral would vanish as well.
  by_contra h
  push Not at h
  let f : ℝ → ℂ := fun s => Complex.exp ((1 + (s : ℂ)*Complex.I)^3/3)
  have hf : Integrable f := by
    simpa [f] using airyContour_exponential_integrable 0
  have hz (u : ℝ) : (∫ s : ℝ, Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))) = 0 := by
    apply Complex.ext
    · change RCLike.re (∫ s : ℝ, Complex.exp
        ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))) = 0
      rw [← integral_re (airyContour_exponential_integrable u)]
      have hp : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      exact (mul_eq_zero.mp (h u)).resolve_left hp
    · simpa using airyContour_exponential_integral_im u
  -- Scaling the frequency shows that the entire Fourier transform is zero.
  have hF : 𝓕 f = 0 := by
    funext w
    have hw := airyContour_exponential_fourier (2 * Real.pi * w)
    have hp : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have hd : (2 * Real.pi * w) / (2 * Real.pi) = w := by field_simp
    rw [hd] at hw
    have hzero := hz (2 * Real.pi * w)
    rw [hw] at hzero
    have he : Complex.exp (-((2 * Real.pi * w : ℝ) : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    simpa [f] using (mul_eq_zero.mp hzero).resolve_left he
  -- Fourier inversion at zero contradicts nonvanishing of the exponential.
  have hFi : Integrable (𝓕 f) := by rw [hF]; exact integrable_zero _ _ _
  have hc : ContinuousAt f 0 := by dsimp [f]; fun_prop
  have hi := hf.fourierInv_fourier_eq hFi hc
  rw [hF] at hi
  have hn : f 0 ≠ 0 := Complex.exp_ne_zero _
  apply hn
  simpa [Real.fourierInv_eq] using hi.symm

/-- `continuous_airyContour` and `airyContour_nonzero` give a compact interval on which
the square of the contour is uniformly positive. -/
private theorem airyContour_positive_interval :
    ∃ A B c : ℝ, A < B ∧ 0 < c ∧ ∀ x ∈ Icc A B,
      c ≤ ((2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
        ((1 + (s : ℂ)*Complex.I)^3/3 - (x : ℂ)*(1 + (s : ℂ)*Complex.I))).re)^2 := by
  -- A nonzero value stays away from zero on a small closed interval.
  let f : ℝ → ℝ := fun x => (2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
    ((1 + (s : ℂ)*Complex.I)^3/3 - (x : ℂ)*(1 + (s : ℂ)*Complex.I))).re
  obtain ⟨x, hx⟩ := airyContour_nonzero.2
  have hpos : 0 < |f x| := abs_pos.mpr hx
  have hc : Continuous f := continuous_airyContour.2
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.mp hc.continuousAt
    (|f x| / 2) (by positivity)
  refine ⟨x - δ/2, x + δ/2, (|f x|/2)^2, by linarith, by positivity, ?_⟩
  intro y hy
  have hd : dist y x < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hf := hδf hd
  rw [Real.dist_eq] at hf
  have hbound : |f x| / 2 ≤ |f y| := by
    have ht := abs_sub_abs_le_abs_sub (f x) (f y)
    rw [abs_sub_comm] at ht
    linarith
  have hs : (|f x|/2)^2 ≤ |f y|^2 := by nlinarith [abs_nonneg (f y)]
  simpa only [sq_abs] using hs

/-- The trace has a linear lower bound, using `continuous_airyContour` and
the contour integrability supplied by `airyContour_integrable`. -/
theorem airyContour_trace_linear_lower_bound :
    (∀ u : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re)) ∧
    (∃ A k : ℝ, 0 < k ∧ ∀ a ≤ A,
      ENNReal.ofReal (k * (A - a)) ≤
        ∫⁻ u in Ici a, ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal
          (((2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
            ((1 + (s : ℂ)*Complex.I)^3/3 - ((u+z : ℝ) : ℂ)*
              (1 + (s : ℂ)*Complex.I))).re)^2)) := by
  -- Retain the accepted integrability of every contour in the statement.
  refine ⟨airyContour_integrable, ?_⟩
  -- Fix the interval and its positive uniform squared bound.
  obtain ⟨A, B, c, hAB, hc, hbound⟩ := airyContour_positive_interval
  let f : ℝ → ℝ := fun x => (2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
    ((1 + (s : ℂ)*Complex.I)^3/3 - (x : ℂ)*(1 + (s : ℂ)*Complex.I))).re
  refine ⟨A, c * (B - A), mul_pos hc (sub_pos.mpr hAB), ?_⟩
  intro a _
  change ENNReal.ofReal ((c * (B - A)) * (A - a)) ≤
    ∫⁻ u in Ici a, ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal ((f (u+z))^2)
  -- Each shifted interval lies in the positive half-line and has the same length.
  have hinner (u : ℝ) (hu : u ≤ A) :
      ENNReal.ofReal (c * (B - A)) ≤
        ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal ((f (u+z))^2) := by
    calc
      ENNReal.ofReal (c * (B - A)) =
          ∫⁻ _z in Icc (A-u) (B-u), ENNReal.ofReal c := by
            rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hc.le]
            congr 1
            ring
      _ ≤ ∫⁻ z in Icc (A-u) (B-u), ENNReal.ofReal ((f (u+z))^2) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        apply ENNReal.ofReal_le_ofReal
        apply hbound (u+z)
        constructor <;> linarith [hz.1, hz.2]
      _ ≤ ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal ((f (u+z))^2) := by
        apply lintegral_mono_set
        intro z hz
        change 0 ≤ z
        linarith [hz.1]
  -- Integrate that fixed lower bound on the outer interval [a,A].
  calc
    ENNReal.ofReal ((c * (B - A)) * (A - a)) =
        ∫⁻ _u in Icc a A, ENNReal.ofReal (c * (B - A)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul
            (mul_nonneg hc.le (sub_nonneg.mpr hAB.le))]
    _ ≤ ∫⁻ u in Icc a A, ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal ((f (u+z))^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hinner u hu.2
    _ ≤ ∫⁻ u in Ici a, ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal ((f (u+z))^2) := by
      apply lintegral_mono_set
      exact Icc_subset_Ici_self


/-- The equal-time Airy trace diverges as the threshold tends to minus infinity,
by `airyContour_integrable` and `tendsto_nhds_top_mono`. -/
theorem airyContour_trace_tendsto_top :
    (∀ u : ℝ, Integrable (fun s : ℝ => (Complex.exp
      ((1 + (s : ℂ)*Complex.I)^3/3 - (u : ℂ)*(1 + (s : ℂ)*Complex.I))).re)) ∧
    Tendsto (fun a : ℝ =>
      ∫⁻ u in Ici a, ∫⁻ z in Ici (0 : ℝ), ENNReal.ofReal
        (((2 * Real.pi)⁻¹ * ∫ s : ℝ, (Complex.exp
          ((1 + (s : ℂ)*Complex.I)^3/3 - ((u+z : ℝ) : ℂ)*
            (1 + (s : ℂ)*Complex.I))).re)^2)) atBot (𝓝 (⊤ : ENNReal)) := by
  -- Retain the accepted integrability of every contour in the statement.
  refine ⟨airyContour_integrable, ?_⟩
  -- The linear lower bound tends to infinity as the threshold moves left.
  obtain ⟨A, k, hk, hbound⟩ := airyContour_trace_linear_lower_bound.2
  have hsub : Tendsto (fun a : ℝ => A - a) atBot atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_left atBot A (tendsto_neg_atBot_atTop :
        Tendsto (fun a : ℝ => -a) atBot atTop))
  have hlinear : Tendsto (fun a : ℝ => ENNReal.ofReal (k * (A-a))) atBot (𝓝 (⊤ : ENNReal)) :=
    ENNReal.tendsto_ofReal_atTop.comp (hsub.const_mul_atTop hk)
  -- The trace dominates it eventually.
  apply tendsto_nhds_top_mono hlinear
  filter_upwards [eventually_le_atBot A] with a ha
  exact hbound a ha

end PathLaws
