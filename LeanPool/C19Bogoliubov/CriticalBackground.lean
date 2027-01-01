/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.AcousticPolynomial

/-! # The native restoring threshold and its exact acoustic scaling -/

@[expose] public section
namespace C19Bogoliubov

open C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

/-- Distance below the vacuum where the mixed radial restoring determinant vanishes. -/
def criticalDistance : ℝ := Real.sqrt (Real.sqrt (19^8/15))

theorem critical_distance_positive : 0 < criticalDistance := by
  unfold criticalDistance
  positivity

theorem critical_distance_fourth : criticalDistance^4 = (19:ℝ)^8/15 := by
  have h₁ : (Real.sqrt ((19:ℝ)^8/15))^2 = (19:ℝ)^8/15 := Real.sq_sqrt (by positivity)
  have h₂ : criticalDistance^2 = Real.sqrt ((19:ℝ)^8/15) := Real.sq_sqrt (by positivity)
  rw [show criticalDistance^4=(criticalDistance^2)^2 by ring,h₂,h₁]

theorem critical_distance_lt_vacuum : criticalDistance < 361 := by
  apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
  rw [critical_distance_fourth]
  norm_num

/-- Uniform χ density at a distance `t` further into the restoring side. -/
def criticalDensity (t : ℝ) : ℝ := 361-criticalDistance-t

/-- Difference quotient of the bare well slope at the restoring threshold. -/
def wellRise (t : ℝ) : ℝ :=
  (15/19^8)*(4*criticalDistance^3+6*criticalDistance^2*t+4*criticalDistance*t^2+t^3)

theorem critical_density_continuous : Continuous criticalDensity := by
  unfold criticalDensity
  fun_prop

theorem well_slope_crossing (t : ℝ) :
    wellSlope (criticalDensity t)-1 = t*wellRise t := by
  unfold wellSlope criticalDensity wellRise
  linear_combination (15/(19:ℝ)^8)*critical_distance_fourth

theorem critical_well_slope : wellSlope (criticalDensity 0) = 1 := by
  have h := well_slope_crossing 0
  rw [zero_mul, sub_eq_zero] at h
  exact h

theorem restoring_side {t : ℝ} (ht : 0 < t) : 1 < wellSlope (criticalDensity t) := by
  have h : 0 < wellRise t := by unfold wellRise; positivity [critical_distance_positive]
  linarith [well_slope_crossing t, mul_pos ht h]

theorem critical_occupation : occupation (criticalDensity 0) = criticalDistance/5 := by
  unfold occupation calibrationWell criticalDensity
  linear_combination (3*criticalDistance/(19:ℝ)^8)*critical_distance_fourth

theorem critical_rate : restRate (criticalDensity 0) = 361-4*criticalDistance/5 := by
  rw [restRate,critical_occupation]
  unfold criticalDensity
  ring

theorem critical_background : Background (criticalDensity 0) := by
  constructor
  · unfold criticalDensity
    linarith [critical_distance_lt_vacuum]
  · unfold criticalDensity
    linarith [critical_distance_positive]
  · rw [critical_rate]
    linarith [critical_distance_positive]

/-- The restoring threshold is the unique admissible zero of the radial determinant. -/
theorem critical_density_unique {b : ℝ} (hb : Background b) :
    radialRest b = 0 ↔ b = criticalDensity 0 := by
  constructor
  · intro h
    rw [radial_rest_identity] at h
    have ha : 0 < occupation b := occupation_pos hb.belowVacuum
    have hprod : 4*occupation b*b ≠ 0 := by positivity [hb.positive]
    have hw : wellSlope b=1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hprod)
    have h₄ : (361-b)^4 = criticalDistance^4 := by
      unfold wellSlope at hw
      rw [critical_distance_fourth]
      linear_combination ((19:ℝ)^8/15)*hw
    have hp : 0 ≤ 361-b := by linarith [hb.belowVacuum]
    have hq := critical_distance_positive.le
    have he : 361-b = criticalDistance := by
      rcases lt_trichotomy (361-b) criticalDistance with hl | he | hr
      · exact ((pow_lt_pow_left₀ hl hp (by decide : (4:ℕ) ≠ 0)).ne h₄).elim
      · exact he
      · exact ((pow_lt_pow_left₀ hr hq (by decide : (4:ℕ) ≠ 0)).ne h₄.symm).elim
    unfold criticalDensity
    linarith
  · rintro rfl
    rw [radial_rest_identity, critical_well_slope, sub_self, mul_zero]

theorem background_near_critical : ∀ᶠ t in 𝓝 (0:ℝ), Background (criticalDensity t) := by
  have hb : Tendsto criticalDensity (𝓝 0) (𝓝 (criticalDensity 0)) :=
    critical_density_continuous.continuousAt
  have hc : Continuous (fun t => restRate (criticalDensity t)) := by
    unfold restRate occupation calibrationWell criticalDensity
    fun_prop
  have ht : Tendsto (fun t => restRate (criticalDensity t)) (𝓝 0)
      (𝓝 (restRate (criticalDensity 0))) := hc.continuousAt
  have hh : restRate (criticalDensity 0) < 361 := by
    rw [critical_rate]
    linarith [critical_distance_positive]
  filter_upwards [hb.eventually (lt_mem_nhds critical_background.positive),
    hb.eventually (gt_mem_nhds critical_background.belowVacuum),ht.eventually (gt_mem_nhds hh)]
    with t h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃.le⟩

/-- Radial restoring determinant per unit distance from the threshold. -/
def scaledRadialRest (t : ℝ) : ℝ :=
  4*occupation (criticalDensity t)*criticalDensity t*wellRise t

theorem radial_rest_scaled (t : ℝ) :
    radialRest (criticalDensity t) = t*scaledRadialRest t := by
  rw [radial_rest_identity, well_slope_crossing]
  unfold scaledRadialRest
  ring

theorem scaled_radial_rest_positive : 0 < scaledRadialRest 0 := by
  have hb := critical_background.positive
  have hm := critical_distance_positive
  unfold scaledRadialRest wellRise
  rw [critical_occupation]
  positivity

theorem critical_phase_block :
    phaseBlock (criticalDensity 0) 0 = 2*gamma*criticalDensity 0 := by
  unfold phaseBlock matterGap regulatorGap matterStiffness regulatorStiffness mixingSquared
  ring

theorem critical_phase_positive : 0 < phaseBlock (criticalDensity 0) 0 := by
  rw [critical_phase_block]
  unfold gamma
  positivity [critical_background.positive]

theorem critical_radial_linear :
    radialLinear (criticalDensity 0) 0 =
      4*occupation (criticalDensity 0) +
        2*gamma*(criticalDensity 0-occupation (criticalDensity 0))^2 := by
  unfold radialLinear regulatorGap matterGap regulatorStiffness matterStiffness chiRadial
  rw [critical_well_slope]
  ring

theorem critical_radial_linear_positive : 0 < radialLinear (criticalDensity 0) 0 := by
  rw [critical_radial_linear,critical_occupation]
  unfold gamma
  positivity [critical_distance_positive]

theorem critical_carrier_sine_positive : 0 < carrierSinSq (criticalDensity 0) := by
  have hp := background_rate_pos critical_background
  have hh := critical_background.carrierBand
  unfold carrierSinSq centeredPhaseRateSq timeStep
  apply mul_pos (by norm_num) (mul_pos hp ?_)
  norm_num
  linarith

theorem critical_chi_radial_positive : 0 < chiRadial (criticalDensity 0) := by
  unfold chiRadial
  rw [critical_well_slope]
  positivity [critical_background.positive]

theorem critical_regulator_stiffness_positive : 0 < regulatorStiffness (criticalDensity 0) := by
  unfold regulatorStiffness gamma
  rw [critical_occupation]
  positivity [critical_distance_positive]

/-- The exact near-critical determinant with the vanishing common factors removed. -/
def criticalAcoustic (t k s : ℝ) : ℝ :=
  let b := criticalDensity t
  (scaledRadialRest t+k*radialLinear b (t*s)+t*k^2*phaseBlock b (t*s))*phaseBlock b (t*s) -
    carrierSinSq b*s*(timeFactor-t^2*k*s)*
      (chiRadial b+t*k*regulatorGap b (t*s))*regulatorGap b (t*s)

theorem critical_acoustic_exact (t k s : ℝ) :
    determinant (criticalDensity t) (t*k) (-(t*k)*(t*s)) =
      (t*k)^2*t*criticalAcoustic t k s := by
  rw [acoustic_native]
  unfold acoustic criticalAcoustic
  rw [radial_rest_scaled]
  ring

/-- Positive time coefficient in the slow-scale characteristic equation. -/
def slowTimeWeight : ℝ :=
  carrierSinSq (criticalDensity 0)*timeFactor*chiRadial (criticalDensity 0)*
    regulatorStiffness (criticalDensity 0)

theorem slow_time_weight_positive : 0 < slowTimeWeight := by
  have ht : 0 < timeFactor := by norm_num [timeFactor, timeStep]
  exact mul_pos (mul_pos (mul_pos critical_carrier_sine_positive ht)
    critical_chi_radial_positive) critical_regulator_stiffness_positive

/-- Positive coefficient of the spatial symbol in squared slow frequency. -/
def soundCoefficient : ℝ :=
  phaseBlock (criticalDensity 0) 0*scaledRadialRest 0/slowTimeWeight

/-- Positive coefficient of the squared spatial symbol in squared slow frequency. -/
def quantumCoefficient : ℝ :=
  phaseBlock (criticalDensity 0) 0*radialLinear (criticalDensity 0) 0/slowTimeWeight

theorem slow_coefficients_positive : 0 < soundCoefficient ∧ 0 < quantumCoefficient := by
  unfold soundCoefficient quantumCoefficient
  constructor <;> positivity [critical_phase_positive, scaled_radial_rest_positive,
    slow_time_weight_positive, critical_radial_linear_positive]

theorem critical_acoustic_zero (k s : ℝ) :
    criticalAcoustic 0 k s = slowTimeWeight*(soundCoefficient+quantumCoefficient*k-s) := by
  unfold criticalAcoustic soundCoefficient quantumCoefficient
  simp only [zero_mul, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, add_zero]
  unfold regulatorGap
  simp only [sub_zero]
  field_simp [slow_time_weight_positive.ne']
  unfold slowTimeWeight
  ring

theorem critical_rate_continuous (t k : ℝ) : Continuous (criticalAcoustic t k) := by
  unfold criticalAcoustic radialLinear phaseBlock matterGap regulatorGap
  fun_prop

theorem critical_parameter_continuous (s : ℝ) :
    Continuous (fun p : ℝ × ℝ => criticalAcoustic p.1 p.2 s) := by
  unfold criticalAcoustic scaledRadialRest criticalDensity wellRise radialLinear phaseBlock
    matterGap regulatorGap matterStiffness regulatorStiffness mixingSquared chiRadial
    carrierCos carrierSinSq centeredPhaseRateSq restRate occupation calibrationWell wellSlope
  fun_prop

end
end C19Bogoliubov
