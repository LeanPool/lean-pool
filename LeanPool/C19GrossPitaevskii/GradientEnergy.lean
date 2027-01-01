/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.CriticalResponse

/-! # The origin of the gradient correction in the native quadratic energy -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining
noncomputable section

/-- Product of the occupied matter and regulator amplitudes. -/
def backgroundAmplitudeProduct : ℝ :=
  matterAmplitude thresholdDensity * chiAmplitude thresholdDensity

theorem background_amplitude_product_sq :
    backgroundAmplitudeProduct^2 = thresholdOccupation * thresholdDensity := by
  unfold backgroundAmplitudeProduct thresholdOccupation
  have hb : Background thresholdDensity := critical_background
  rw [mul_pow, matter_sq hb, chi_sq hb]

/-- The native quadratic gradient cost in the two polarized coordinates. -/
def gradientEnergy (matter regulator : ℝ) : ℝ :=
  gamma * thresholdDensity * matter^2 +
    2 * gamma * backgroundAmplitudeProduct * matter * regulator +
    regulatorStiffness thresholdDensity * regulator^2

/-- Angular χ adjustment selected by its spatial row. -/
def phaseLift (x : ℝ) : ℝ :=
  -(gamma * backgroundAmplitudeProduct / regulatorStiffness thresholdDensity) * x

/-- Radial χ adjustment selected by variation along the occupied exact orbits. -/
def radialLift (x : ℝ) : ℝ := -(backgroundAmplitudeProduct / thresholdDensity) * x

theorem angular_lift_from_native_gradient (k : ℝ) {x : ℝ} (hk : k ≠ 0) :
    -(phaseMix thresholdDensity k * x) / phaseDiagonal thresholdDensity k 0 = phaseLift x := by
  have hd : regulatorStiffness thresholdDensity ≠ 0 := critical_regulator_stiffness_positive.ne'
  rw [phaseDiagonal]
  unfold phaseMix phaseLift backgroundAmplitudeProduct chiSpatial regulatorStiffness
  rw [zero_add]
  change -(matterAmplitude thresholdDensity * chiAmplitude thresholdDensity * (gamma * k) * x) /
      (regulatorStiffness thresholdDensity * k) =
    -(gamma * (matterAmplitude thresholdDensity * chiAmplitude thresholdDensity) /
      regulatorStiffness thresholdDensity) * x
  field_simp [hk, hd]

theorem radial_lift_from_native_well (x : ℝ) :
    -(realMix thresholdDensity 0 * x) / radialDiagonal thresholdDensity 0 0 = radialLift x := by
  unfold realMix radialDiagonal chiSpatial radialLift backgroundAmplitudeProduct
  rw [threshold_chi_radial]
  simp only [mul_zero, zero_add, add_zero]
  field_simp [threshold_density_pos.ne']

theorem gradient_energy_square (x y : ℝ) :
    gradientEnergy x y = phaseStiffness * x^2 +
      regulatorStiffness thresholdDensity * (y - phaseLift x)^2 := by
  have hd : regulatorStiffness thresholdDensity ≠ 0 := critical_regulator_stiffness_positive.ne'
  have hs := background_amplitude_product_sq
  rw [phase_stiffness_as_eliminated]
  unfold gradientEnergy phaseLift
  field_simp [hd]
  linear_combination -(gamma^2 * x^2) * hs

/-- The angular regulator choice is the unique minimizer of the native gradient cost. -/
theorem phase_lift_unique_minimum (x y : ℝ) :
    gradientEnergy (x) (phaseLift x) ≤ gradientEnergy x y ∧
    (gradientEnergy x y = gradientEnergy x (phaseLift x) ↔ y = phaseLift x) := by
  have hd : 0 < regulatorStiffness thresholdDensity := critical_regulator_stiffness_positive
  rw [gradient_energy_square x (phaseLift x), gradient_energy_square x y]
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hd.le (sq_nonneg _))
  · constructor
    · intro h
      have hz : regulatorStiffness thresholdDensity * (y - phaseLift x)^2 = 0 := by linarith
      have hs := (mul_eq_zero.mp hz).resolve_left hd.ne'
      by_contra hne
      exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hs
    · intro h
      rw [h, sub_self]
      ring

theorem live_gradient_lifts_differ (x : ℝ) :
    radialLift x - phaseLift x =
      -(backgroundAmplitudeProduct *
        (regulatorStiffness thresholdDensity - gamma * thresholdDensity) * x /
        (thresholdDensity * regulatorStiffness thresholdDensity)) := by
  have hd : regulatorStiffness thresholdDensity ≠ 0 := critical_regulator_stiffness_positive.ne'
  unfold radialLift phaseLift
  field_simp [threshold_density_pos.ne', hd]
  ring

theorem regulator_gradient_energy_gap (x : ℝ) :
    regulatorStiffness thresholdDensity * (radialLift x - phaseLift x)^2 =
      (amplitudeStiffness - phaseStiffness) * x^2 := by
  have hd : regulatorStiffness thresholdDensity ≠ 0 := critical_regulator_stiffness_positive.ne'
  rw [live_gradient_lifts_differ, stiffness_split]
  rw [neg_sq, div_pow, mul_pow, mul_pow,
    background_amplitude_product_sq]
  field_simp [threshold_density_pos.ne', hd]

theorem radial_gradient_energy (x : ℝ) :
    gradientEnergy x (radialLift x) = amplitudeStiffness * x^2 := by
  rw [gradient_energy_square, regulator_gradient_energy_gap]
  ring

theorem uniform_radial_lift_derivative :
    HasDerivAt (fun a : ℝ => Real.sqrt (balancedChi (a^2)))
      (radialLift 1) (matterAmplitude thresholdDensity) := by
  let a := matterAmplitude thresholdDensity
  let b := thresholdDensity
  have hb : Background b := critical_background
  have hχ : balancedChi (a^2) = b := by
    change balancedChi (matterAmplitude b ^ 2) = b
    rw [matter_sq hb, matter_recovers_balanced_chi hb.belowVacuum.le]
  have hwell : wellSlope b = 1 := critical_well_slope
  have hderiv : HasDerivAt balancedChi (-1) (a^2) := by
    change HasDerivAt balancedChi (-1) (matterAmplitude b ^ 2)
    rw [matter_sq hb]
    simpa only [hwell, inv_one] using balanced_chi_derivative hb.belowVacuum
  have hsquare : HasDerivAt (fun x : ℝ => x^2) (2 * a) a := by
    convert (hasDerivAt_id a).pow 2 using 1
    · rfl
    · norm_num [id_eq]
  have hinner : HasDerivAt (fun x : ℝ => balancedChi (x^2)) (-1 * (2 * a)) a := by
    exact hderiv.comp_of_eq a hsquare rfl
  have hs : balancedChi (a^2) ≠ 0 := by rw [hχ]; exact hb.positive.ne'
  have hcomp := hinner.sqrt hs
  convert hcomp using 1
  rw [hχ]
  have hs₀ : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hb.positive).ne'
  change -(a * Real.sqrt b / b) * 1 = _
  field_simp [hb.positive.ne', hs₀]
  rw [Real.sq_sqrt hb.positive.le]

end
end C19GrossPitaevskii
