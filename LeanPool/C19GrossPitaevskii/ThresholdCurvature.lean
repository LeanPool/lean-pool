/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.FrequencyShift

/-! # Curvature of the occupied frequency law at the restoring threshold -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Filter
open scoped Topology
noncomputable section

/-- Derivative of the bare well slope with respect to the regulator density. -/
def wellCurvature (b : ℝ) : ℝ := 60 * (b - 19^2)^3 / 19^8

theorem well_slope_derivative (b : ℝ) : HasDerivAt wellSlope (wellCurvature b) b := by
  have h := (((hasDerivAt_id b).sub_const ((19 : ℝ)^2)).pow 4).const_mul
    (15 / (19 : ℝ)^8)
  convert h using 1
  · ext x
    change 15 * (x - 19^2)^4 / 19^8 = (15 / 19^8) * (x - 19^2)^4
    ring
  · simp only [wellCurvature, id_eq]
    ring

theorem critical_well_curvature_negative : wellCurvature (criticalDensity 0) < 0 := by
  have h : criticalDensity 0 - (19 : ℝ)^2 = -criticalDistance := by
    unfold criticalDensity
    ring
  rw [wellCurvature, h, Odd.neg_pow (by decide : Odd (3 : ℕ))]
  have hp := mul_pos (show (0 : ℝ) < 60 by norm_num) (pow_pos critical_distance_positive 3)
  have hn : 60 * -(criticalDistance^3) < 0 := by linarith
  exact div_neg_of_neg_of_pos hn (by norm_num)

theorem phase_time_weight_differentiable {b : ℝ} (hb : Background b) :
    DifferentiableAt ℝ phaseTimeWeight b := by
  have hc := (carrier_cos_derivative b).differentiableAt
  have h1 : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) b := differentiableAt_const _
  have hd : DifferentiableAt ℝ (fun b => 1 - carrierCos b ^ 2) b :=
    h1.sub (hc.pow 2)
  have he : (fun b => 1 - carrierCos b ^ 2) = carrierSinSq :=
    funext carrier_sine_square
  rw [he] at hd
  unfold phaseTimeWeight
  have h2 : DifferentiableAt ℝ (fun _ : ℝ => (2 : ℝ)) b := differentiableAt_const _
  exact (h2.mul (hd.sqrt (carrier_sine_sq_pos hb).ne')).div_const _

/-- Derivative of the homogeneous frequency parameterized by matter density. -/
def densityCoupling (n : ℝ) : ℝ := orbitCoupling (balancedChi n)

theorem density_frequency_locally_derivative {b : ℝ} (hb : Background b)
    (hr : restRate b < 361) :
    ∀ᶠ n in 𝓝 (occupation b), HasDerivAt densityFrequency (densityCoupling n) n := by
  filter_upwards [background_open_at_density hb hr, lt_mem_nhds (occupation_pos hb.belowVacuum)]
    with n hn hp
  have h := density_frequency_derivative hn
  rw [balanced_chi_recovers_matter hp.le] at h
  exact h

/-- The nonzero curvature is independent of any spatial wave fit. -/
def thresholdFrequencyCurvature : ℝ :=
  -wellCurvature (criticalDensity 0) / phaseTimeWeight (criticalDensity 0)

theorem threshold_frequency_curvature_pos : 0 < thresholdFrequencyCurvature :=
  div_pos (neg_pos.mpr critical_well_curvature_negative)
    (phase_time_weight_pos critical_background)

/-- At the restoring threshold, the derivative of the local density coupling equals the
positive threshold frequency curvature. -/
theorem density_frequency_curvature :
    HasDerivAt densityCoupling thresholdFrequencyCurvature (occupation (criticalDensity 0)) := by
  let b := criticalDensity 0
  let n := occupation b
  have hb : Background b := critical_background
  have hwb : wellSlope b = 1 := critical_well_slope
  have hbn : balancedChi n = b := matter_recovers_balanced_chi hb.belowVacuum.le
  have hχ : HasDerivAt balancedChi (-1) n := by
    simpa only [hwb, inv_one] using balanced_chi_derivative hb.belowVacuum
  have hdiff : HasDerivAt wellSlope (wellCurvature b) (balancedChi n) := by
    rw [hbn]
    exact well_slope_derivative b
  have hw : HasDerivAt (fun x => wellSlope (balancedChi x)) (-wellCurvature b) n := by
    convert hdiff.comp n hχ using 1
    · rfl
    · ring
  have hw₀ : wellSlope (balancedChi n) ≠ 0 := by rw [hbn, hwb]; exact one_ne_zero
  have hnum := (hw.inv hw₀).const_sub 1
  have hnum' : HasDerivAt (fun x => 1 - (wellSlope (balancedChi x))⁻¹)
      (-wellCurvature b) n := by
    convert hnum using 1
    simp [hbn, hwb]
  have ht' : DifferentiableAt ℝ phaseTimeWeight (balancedChi n) := by
    rw [hbn]
    exact phase_time_weight_differentiable hb
  have ht := (ht'.comp n hχ.differentiableAt).hasDerivAt
  have ht₀ : phaseTimeWeight (balancedChi n) ≠ 0 := by
    rw [hbn]
    exact (phase_time_weight_pos hb).ne'
  convert hnum'.div ht ht₀ using 1
  · rfl
  · change -wellCurvature b / phaseTimeWeight b = _
    change -wellCurvature b / phaseTimeWeight b =
      ((-wellCurvature b) * phaseTimeWeight (balancedChi n) -
        (1 - (wellSlope (balancedChi n))⁻¹) * _) / phaseTimeWeight (balancedChi n)^2
    simp only [hbn, hwb, inv_one, sub_self, zero_mul, sub_zero]
    field_simp [(phase_time_weight_pos hb).ne']

/-- The exact homogeneous frequency curve cannot be affine in a neighborhood of the threshold. -/
theorem no_affine_density_frequency_at_threshold (offset slope : ℝ) :
    ¬ (densityFrequency =ᶠ[𝓝 (occupation (criticalDensity 0))]
      fun n => offset + slope * (n - occupation (criticalDensity 0))) := by
  let n₀ := occupation (criticalDensity 0)
  intro h
  have hloc := density_frequency_locally_derivative critical_background critical_carrier_interior
  have hs : densityCoupling =ᶠ[𝓝 n₀] fun _ => slope := by
    filter_upwards [hloc, h.eventually_nhds] with n hn ha
    have hd : HasDerivAt (fun x => offset + slope * (x - n₀)) slope n := by
      simpa only [mul_one, id_eq] using
        (((hasDerivAt_id n).sub_const n₀).const_mul slope).const_add offset
    exact hn.unique (hd.congr_of_eventuallyEq ha)
  have hzero : HasDerivAt densityCoupling 0 n₀ :=
    (hasDerivAt_const n₀ slope).congr_of_eventuallyEq hs
  exact threshold_frequency_curvature_pos.ne' (density_frequency_curvature.unique hzero)

end
end C19GrossPitaevskii
