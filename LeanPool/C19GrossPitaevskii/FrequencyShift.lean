/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.OccupiedOrbit

/-! # Frequency shift measured on the exact live family -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

theorem rest_rate_derivative (b : ℝ) :
    HasDerivAt restRate (1 - wellSlope b) b := by
  convert (occupation_derivative b).add (hasDerivAt_id b) using 1
  · rfl
  · ring

theorem carrier_cos_derivative (b : ℝ) :
    HasDerivAt carrierCos (-(timeStep^2 / 2) * (1 - wellSlope b)) b := by
  convert ((rest_rate_derivative b).const_mul (timeStep^2 / 2)).const_sub 1 using 1
  · ext y
    unfold carrierCos
    ring
  · ring

theorem orbit_frequency_derivative {b : ℝ} (hb : Background b) :
    HasDerivAt orbitFrequency ((1 - wellSlope b) / phaseTimeWeight b) b := by
  have hc := carrier_cos_interior hb
  have ha := Real.hasDerivAt_arccos hc.1.ne' hc.2.ne
  have hd := ((ha.comp b (carrier_cos_derivative b)).div_const timeStep)
  convert hd using 1
  · rfl
  · unfold phaseTimeWeight
    rw [carrier_sine_square]
    have hs : Real.sqrt (carrierSinSq b) ≠ 0 :=
      (Real.sqrt_pos.mpr (carrier_sine_sq_pos hb)).ne'
    field_simp [tick_pos.ne', hs]

/-- The density derivative of the actual principal frequency after χ adjusts on the live orbit. -/
def orbitCoupling (b : ℝ) : ℝ := (1 - (wellSlope b)⁻¹) / phaseTimeWeight b

theorem density_frequency_derivative {b : ℝ} (hb : Background b) :
    HasDerivAt densityFrequency (orbitCoupling b) (occupation b) := by
  have ho : HasDerivAt orbitFrequency ((1 - wellSlope b) / phaseTimeWeight b)
      (balancedChi (occupation b)) := by
    rw [matter_recovers_balanced_chi hb.belowVacuum.le]
    exact orbit_frequency_derivative hb
  have hc := ho.comp (occupation b) (balanced_chi_derivative hb.belowVacuum)
  convert hc using 1
  · rfl
  · unfold orbitCoupling
    field_simp [(well_slope_pos hb.belowVacuum).ne', (phase_time_weight_pos hb).ne']
    ring

theorem density_frequency_eq_orbit {b : ℝ} (hb : Background b) :
    densityFrequency (occupation b) = orbitFrequency b := by
  unfold densityFrequency
  rw [matter_recovers_balanced_chi hb.belowVacuum.le]

theorem coupling_fraction {b : ℝ} (hb : Background b) :
    orbitCoupling b = (wellSlope b - 1) / (wellSlope b * phaseTimeWeight b) := by
  unfold orbitCoupling
  field_simp [(well_slope_pos hb.belowVacuum).ne', (phase_time_weight_pos hb).ne']

theorem coupling_sign {b : ℝ} (hb : Background b) :
    (0 < orbitCoupling b ↔ 1 < wellSlope b) ∧
    (orbitCoupling b = 0 ↔ wellSlope b = 1) ∧
    (orbitCoupling b < 0 ↔ wellSlope b < 1) := by
  rw [coupling_fraction hb]
  have hs := mul_pos (well_slope_pos hb.belowVacuum) (phase_time_weight_pos hb)
  constructor
  · rw [lt_div_iff₀ hs, zero_mul, sub_pos]
  constructor
  · rw [div_eq_zero_iff, or_iff_left hs.ne', sub_eq_zero]
  · rw [div_lt_iff₀ hs, zero_mul, sub_neg]

theorem coupling_critical_zero : orbitCoupling (criticalDensity 0) = 0 := by
  rw [((coupling_sign critical_background).2.1), critical_well_slope]

theorem density_frequency_flat_at_threshold :
    HasDerivAt densityFrequency 0 (occupation (criticalDensity 0)) := by
  simpa only [coupling_critical_zero] using density_frequency_derivative critical_background

/-- Finite frequency shift per unit regulator detuning as the threshold is approached. -/
def scaledCoupling : ℝ := wellRise 0 / phaseTimeWeight (criticalDensity 0)

theorem scaled_coupling_positive : 0 < scaledCoupling := by
  unfold scaledCoupling wellRise
  positivity [critical_distance_positive, phase_time_weight_pos critical_background]

theorem detuned_coupling_exact {t : ℝ} (hb : Background (criticalDensity t)) :
    orbitCoupling (criticalDensity t) =
      t * (wellRise t / (wellSlope (criticalDensity t) * phaseTimeWeight (criticalDensity t))) := by
  rw [coupling_fraction hb, well_slope_crossing, mul_div_assoc]

theorem continuous_phase_time_weight : Continuous phaseTimeWeight := by
  unfold phaseTimeWeight carrierSinSq centeredPhaseRateSq
  have h : Continuous (fun b => 1 - timeStep^2 * restRate b / 4) :=
    continuous_const.sub ((continuous_const.mul rest_rate_continuous).div_const _)
  exact (continuous_const.mul
    ((continuous_const.mul (rest_rate_continuous.mul h)).sqrt)).div_const _

theorem scaled_coupling_limit :
    Tendsto (fun t => orbitCoupling (criticalDensity t) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 scaledCoupling) := by
  have hw : Continuous fun t => wellSlope (criticalDensity t) := by
    unfold wellSlope
    have hp : Continuous (fun t => 15 * (criticalDensity t - (19 : ℝ)^2)^4) :=
      continuous_const.mul ((critical_density_continuous.sub continuous_const).pow 4)
    exact hp.div_const _
  have hwt : Continuous fun t => phaseTimeWeight (criticalDensity t) :=
    continuous_phase_time_weight.comp critical_density_continuous
  have hwr : Continuous wellRise := by unfold wellRise; fun_prop
  have h0 : wellSlope (criticalDensity 0) * phaseTimeWeight (criticalDensity 0) ≠ 0 := by
    rw [critical_well_slope, one_mul]
    exact (phase_time_weight_pos critical_background).ne'
  have hlim := hwr.continuousAt.tendsto.div
    ((hw.mul hwt).continuousAt.tendsto) h0
  change Tendsto
    (fun t => wellRise t / (wellSlope (criticalDensity t) * phaseTimeWeight (criticalDensity t)))
    (𝓝 (0 : ℝ)) (𝓝 (wellRise 0 / (wellSlope (criticalDensity 0) *
      phaseTimeWeight (criticalDensity 0)))) at hlim
  have hlim' : Tendsto
      (fun t => wellRise t / (wellSlope (criticalDensity t) * phaseTimeWeight (criticalDensity t)))
      (𝓝[>] (0 : ℝ)) (𝓝 scaledCoupling) := by
    simpa only [critical_well_slope, one_mul, scaledCoupling] using
      hlim.mono_left nhdsWithin_le_nhds
  refine hlim'.congr' ?_
  filter_upwards [background_near_critical.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hb ht
  rw [detuned_coupling_exact hb, mul_div_cancel_left₀ _ (ne_of_gt (mem_Ioi.mp ht))]

end
end C19GrossPitaevskii
