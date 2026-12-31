/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Bessel.SineWeightFacts
public import Mathlib.MeasureTheory.Integral.Prod

/-! # SineProduct for the finite-width cubic Bessel profile -/

@[expose] public section

namespace C19Bessel

open MeasureTheory

/-- Half-width of the prepared transverse sine chart. -/
noncomputable def sineChartExtent : ℝ := Real.sin (2 * Real.pi/25)

/-- Square domain of the prepared two-dimensional sine chart. -/
noncomputable def sineChartSquare : Set (ℝ × ℝ) :=
  Set.Icc (-sineChartExtent) sineChartExtent ×ˢ
    Set.Icc (-sineChartExtent) sineChartExtent

/-- Prepared transverse kernel in sine-chart coordinates. -/
noncomputable def preparedSineChartKernel
    (site : Stage1Native.SharedAction.CubicSite) (p : ℝ × ℝ) : ℂ :=
  (preparedSinePlaneWeight p : ℂ) *
    (((1 / Real.sqrt (1 - p.1 ^ 2)) *
      (1 / Real.sqrt (1 - p.2 ^ 2)) : ℝ) : ℂ) *
    C19Airy.phase ((site 0 : ℝ) * Real.arcsin p.1 +
      (site 1 : ℝ) * Real.arcsin p.2)

/-- Ideal transverse sine-chart integral for profile comparison. -/
noncomputable def preparedIdealSineIntegral
    (site : Stage1Native.SharedAction.CubicSite) : ℂ :=
  ∫ p in sineChartSquare,
    (preparedSinePlaneWeight p : ℂ) *
      C19Airy.phase ((site 0 : ℝ) * p.1 + (site 1 : ℝ) * p.2)
    ∂(volume.prod volume)

private theorem sine_extent_bounds : 0 < sineChartExtent ∧ sineChartExtent < 1 :=
  wide_sine_bound

theorem prepared_sine_chart_kernel_on_square
    (site : Stage1Native.SharedAction.CubicSite)
    (p : ℝ × ℝ) (hp : p ∈ sineChartSquare) :
    preparedSineChartKernel site p =
      (1 / Real.sqrt (1 - p.1 ^ 2) : ℝ) •
        ((1 / Real.sqrt (1 - p.2 ^ 2) : ℝ) •
          preparedAngleIntegrand site (Real.arcsin p.1) (Real.arcsin p.2)) := by
  have hσ := sine_extent_bounds
  have hu : |p.1| ≤ 1 := by
    apply (abs_le.mpr hp.1).trans
    exact le_of_lt hσ.2
  have hv : |p.2| ≤ 1 := by
    apply (abs_le.mpr hp.2).trans
    exact le_of_lt hσ.2
  rw [prepared_angle_integrand_sine_weight site p.1 p.2 hu hv]
  simp only [preparedSineChartKernel, Complex.real_smul, Complex.ofReal_mul]
  ring_nf

/-- Fubini identifies the double sine-chart integral with a product integral.
The integrability premise is discharged from the compact prepared chart in
the quantitative profile theorem. -/
theorem prepared_sine_integral_eq_product
    (site : Stage1Native.SharedAction.CubicSite)
    (hint : Integrable (preparedSineChartKernel site)
      ((volume.prod volume).restrict sineChartSquare)) :
    preparedSinePlaneIntegral site =
      ∫ p in sineChartSquare, preparedSineChartKernel site p
        ∂(volume.prod volume) := by
  let S : Set ℝ := Set.Icc (-sineChartExtent) sineChartExtent
  have hσ : -sineChartExtent ≤ sineChartExtent := by
    have h := sine_extent_bounds
    linarith
  have hI (f : ℝ → ℂ) :
      (∫ x in S, f x) =
        ∫ x in (-sineChartExtent)..sineChartExtent, f x := by
    rw [integral_Icc_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le hσ).symm
  have hinner (u : ℝ) (hu : u ∈ S) :
      (1 / Real.sqrt (1 - u ^ 2) : ℝ) •
        (∫ v in (-sineChartExtent)..sineChartExtent,
          (1 / Real.sqrt (1 - v ^ 2) : ℝ) •
            preparedAngleIntegrand site (Real.arcsin u) (Real.arcsin v)) =
      ∫ v in (-sineChartExtent)..sineChartExtent,
        preparedSineChartKernel site (u,v) := by
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro v hv
    have hvS : v ∈ S := by simpa only [Set.uIcc_of_le hσ] using hv
    exact (prepared_sine_chart_kernel_on_square site (u,v)
      ⟨hu, hvS⟩).symm
  have hnested : preparedSinePlaneIntegral site =
      ∫ u in S, ∫ v in S, preparedSineChartKernel site (u,v) := by
    unfold preparedSinePlaneIntegral
    change (∫ u in (-sineChartExtent)..sineChartExtent,
      (1 / Real.sqrt (1 - u ^ 2) : ℝ) •
        (∫ v in (-sineChartExtent)..sineChartExtent,
          (1 / Real.sqrt (1 - v ^ 2) : ℝ) •
            preparedAngleIntegrand site (Real.arcsin u) (Real.arcsin v))) = _
    rw [← hI]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change (1 / Real.sqrt (1 - u ^ 2) : ℝ) •
      (∫ v in (-sineChartExtent)..sineChartExtent,
        (1 / Real.sqrt (1 - v ^ 2) : ℝ) •
          preparedAngleIntegrand site (Real.arcsin u) (Real.arcsin v)) =
      ∫ v in S, preparedSineChartKernel site (u,v)
    rw [hinner u hu, hI]
  have hm : ((volume.restrict S).prod (volume.restrict S)) =
      (volume.prod volume).restrict sineChartSquare := by
    exact Measure.prod_restrict S S
  rw [hnested]
  change (∫ u, ∫ v, preparedSineChartKernel site (u,v)
      ∂volume.restrict S ∂volume.restrict S) =
    ∫ p, preparedSineChartKernel site p
      ∂(volume.prod volume).restrict sineChartSquare
  rw [← hm]
  exact (MeasureTheory.integral_prod _ (by simpa only [hm] using hint)).symm

private theorem sine_chart_square_compact : IsCompact sineChartSquare := by
  exact isCompact_Icc.prod isCompact_Icc

private theorem prepared_sine_plane_weight_continuous :
    Continuous preparedSinePlaneWeight := by
  unfold preparedSinePlaneWeight preparedSineRadialWeight
  fun_prop (disch := norm_num)

private theorem prepared_sine_chart_kernel_continuousOn
    (site : Stage1Native.SharedAction.CubicSite) :
    ContinuousOn (preparedSineChartKernel site) sineChartSquare := by
  intro p hp
  have hσ := sine_extent_bounds
  have hu : |p.1| < 1 := (abs_le.mpr hp.1).trans_lt hσ.2
  have hv : |p.2| < 1 := (abs_le.mpr hp.2).trans_lt hσ.2
  have hru : 0 < 1 - p.1 ^ 2 := by
    have h := mul_pos (by linarith [(abs_lt.mp hu).2] : 0 < 1 - p.1)
      (by linarith [(abs_lt.mp hu).1] : 0 < 1 + p.1)
    nlinarith
  have hrv : 0 < 1 - p.2 ^ 2 := by
    have h := mul_pos (by linarith [(abs_lt.mp hv).2] : 0 < 1 - p.2)
      (by linarith [(abs_lt.mp hv).1] : 0 < 1 + p.2)
    nlinarith
  have hsu : Real.sqrt (1 - p.1 ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hru)
  have hsv : Real.sqrt (1 - p.2 ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 hrv)
  apply ContinuousAt.continuousWithinAt
  unfold preparedSineChartKernel preparedSinePlaneWeight
    preparedSineRadialWeight C19Airy.phase
  fun_prop (disch := assumption)

theorem prepared_sine_chart_kernel_integrable
    (site : Stage1Native.SharedAction.CubicSite) :
    Integrable (preparedSineChartKernel site)
      ((volume.prod volume).restrict sineChartSquare) :=
  (prepared_sine_chart_kernel_continuousOn site).integrableOn_compact
    sine_chart_square_compact

theorem prepared_sine_plane_weight_integrable :
    Integrable preparedSinePlaneWeight
      ((volume.prod volume).restrict sineChartSquare) :=
  prepared_sine_plane_weight_continuous.continuousOn.integrableOn_compact
    sine_chart_square_compact

theorem prepared_ideal_sine_kernel_integrable
    (site : Stage1Native.SharedAction.CubicSite) :
    Integrable (fun p : ℝ × ℝ =>
      (preparedSinePlaneWeight p : ℂ) *
        C19Airy.phase ((site 0 : ℝ) * p.1 + (site 1 : ℝ) * p.2))
      ((volume.prod volume).restrict sineChartSquare) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      (preparedSinePlaneWeight p : ℂ) *
        C19Airy.phase ((site 0 : ℝ) * p.1 + (site 1 : ℝ) * p.2)) := by
    unfold preparedSinePlaneWeight preparedSineRadialWeight C19Airy.phase
    fun_prop (disch := norm_num)
  exact hc.continuousOn.integrableOn_compact sine_chart_square_compact

/-- Quantitative chart error for the same native prepared ring: no ideal
ring or frozen wave is substituted. -/
theorem prepared_sine_chart_error
    (site : Stage1Native.SharedAction.CubicSite) :
    ‖preparedSinePlaneIntegral site - preparedIdealSineIntegral site‖ ≤
      ((625 / 624 : ℝ) ^ 2 *
          (|(site 0 : ℝ)|+|(site 1 : ℝ)|) * ((2 / 25 : ℝ) ^ 3 / 6) +
        ((625 / 624 : ℝ) ^ 2 - 1)) *
        (∫ p in sineChartSquare, preparedSinePlaneWeight p
          ∂(volume.prod volume)) := by
  let μ := (volume.prod volume).restrict sineChartSquare
  have hw : Integrable preparedSinePlaneWeight μ :=
    prepared_sine_plane_weight_integrable
  have hp : ∀ᵐ p ∂μ, 0 ≤ preparedSinePlaneWeight p :=
    Filter.Eventually.of_forall prepared_sine_plane_weight_nonneg
  have hs : ∀ᵐ p ∂μ, preparedSinePlaneWeight p ≠ 0 →
      |p.1| ≤ (1 / 25 : ℝ) ∧ |p.2| ≤ (1 / 25 : ℝ) :=
    Filter.Eventually.of_forall prepared_sine_plane_weight_support
  have ha : Integrable (fun p : ℝ × ℝ =>
      (preparedSinePlaneWeight p : ℂ) *
        (((((1 / Real.sqrt (1 - p.1 ^ 2)) *
          (1 / Real.sqrt (1 - p.2 ^ 2))) : ℝ) : ℂ) *
          C19Airy.phase ((site 0 : ℝ) * Real.arcsin p.1 +
            (site 1 : ℝ) * Real.arcsin p.2))) μ := by
    convert prepared_sine_chart_kernel_integrable site using 1
    funext p
    simp only [preparedSineChartKernel]
    ring
  have hi : Integrable (fun p : ℝ × ℝ =>
      (preparedSinePlaneWeight p : ℂ) *
        C19Airy.phase ((site 0 : ℝ) * p.1 + (site 1 : ℝ) * p.2)) μ :=
    prepared_ideal_sine_kernel_integrable site
  have h := sine_chart_taper_integral_error μ preparedSinePlaneWeight
    (site 0 : ℝ) (site 1 : ℝ) hw hp hs ha hi
  rw [prepared_sine_integral_eq_product site
    (prepared_sine_chart_kernel_integrable site)]
  simpa only [preparedIdealSineIntegral, preparedSineChartKernel, mul_assoc,
    μ] using h

end C19Bessel
