/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.LiveResponse

/-! # The separate phase and amplitude responses on the Bogoliubov scaling -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Filter
open scoped Topology
noncomputable section

/-- Squared χ amplitude at the unique radial restoring threshold. -/
def thresholdDensity : ℝ := criticalDensity 0

/-- Matter population of the threshold orbit. -/
def thresholdOccupation : ℝ := occupation thresholdDensity

theorem threshold_occupation_pos : 0 < thresholdOccupation :=
  occupation_pos critical_background.belowVacuum

theorem threshold_density_pos : 0 < thresholdDensity := critical_background.positive

theorem threshold_density_lt_vacuum : thresholdDensity < 361 :=
  critical_background.belowVacuum

/-- Phase cost per spatial symbol, after solving the χ phase row. -/
def phaseStiffness : ℝ := phaseBlock thresholdDensity 0 / regulatorStiffness thresholdDensity

/-- Coefficient of the spatial symbol in the radial matter row at the threshold. -/
def amplitudeStiffness : ℝ := radialLinear thresholdDensity 0 / chiRadial thresholdDensity

/-- Homogeneous radial response per unit distance into the restoring side. -/
def homogeneousResponse : ℝ := scaledRadialRest 0 / chiRadial thresholdDensity

theorem phase_stiffness_pos : 0 < phaseStiffness :=
  div_pos critical_phase_positive critical_regulator_stiffness_positive

theorem amplitude_stiffness_pos : 0 < amplitudeStiffness :=
  div_pos critical_radial_linear_positive critical_chi_radial_positive

theorem threshold_chi_radial : chiRadial thresholdDensity = 2 * thresholdDensity := by
  unfold chiRadial
  change 2 * thresholdDensity * wellSlope (criticalDensity 0) = _
  rw [critical_well_slope, mul_one]

theorem phase_stiffness_as_eliminated :
    phaseStiffness = gamma * thresholdDensity -
      gamma^2 * thresholdOccupation * thresholdDensity / regulatorStiffness thresholdDensity := by
  have hd : regulatorStiffness thresholdDensity ≠ 0 := critical_regulator_stiffness_positive.ne'
  unfold phaseStiffness phaseBlock matterGap regulatorGap matterStiffness mixingSquared
    thresholdOccupation
  field_simp [hd]
  ring

theorem amplitude_stiffness_as_eliminated :
    amplitudeStiffness = gamma * thresholdDensity - 2 * gamma * thresholdOccupation +
      regulatorStiffness thresholdDensity * thresholdOccupation / thresholdDensity := by
  unfold amplitudeStiffness
  change radialLinear (criticalDensity 0) 0 / chiRadial thresholdDensity = _
  rw [critical_radial_linear, threshold_chi_radial]
  change (4 * thresholdOccupation + 2 * gamma * (thresholdDensity - thresholdOccupation)^2) /
      (2 * thresholdDensity) = _
  unfold regulatorStiffness thresholdOccupation
  field_simp [threshold_density_pos.ne']
  ring

/-- Live χ relaxes the phase and radial spatial responses by different amounts. -/
theorem stiffness_split :
    amplitudeStiffness - phaseStiffness =
      thresholdOccupation * (regulatorStiffness thresholdDensity - gamma * thresholdDensity)^2 /
        (thresholdDensity * regulatorStiffness thresholdDensity) := by
  rw [amplitude_stiffness_as_eliminated, phase_stiffness_as_eliminated]
  have hd : regulatorStiffness thresholdDensity ≠ 0 := critical_regulator_stiffness_positive.ne'
  field_simp [threshold_density_pos.ne', hd]
  ring

theorem regulator_stiffness_above_matter :
    gamma * thresholdDensity < regulatorStiffness thresholdDensity := by
  have hg : 0 < gamma := by norm_num [gamma]
  have hb : gamma * thresholdDensity < 2 := by
    calc
      gamma * thresholdDensity < gamma * 361 :=
        mul_lt_mul_of_pos_left threshold_density_lt_vacuum hg
      _ = 2 := by norm_num [gamma]
  change gamma * thresholdDensity < 2 + gamma * thresholdOccupation
  linarith [mul_pos hg threshold_occupation_pos]

theorem phase_stiffness_lt_amplitude : phaseStiffness < amplitudeStiffness := by
  apply sub_pos.mp
  rw [stiffness_split]
  have h : 0 < regulatorStiffness thresholdDensity - gamma * thresholdDensity :=
    sub_pos.mpr regulator_stiffness_above_matter
  exact div_pos (mul_pos threshold_occupation_pos (pow_pos h 2))
    (mul_pos threshold_density_pos critical_regulator_stiffness_positive)

theorem homogeneous_response_from_density_shift :
    homogeneousResponse =
      2 * thresholdOccupation * scaledCoupling * phaseTimeWeight thresholdDensity := by
  unfold homogeneousResponse scaledRadialRest scaledCoupling
  rw [threshold_chi_radial]
  change (4 * thresholdOccupation * thresholdDensity * wellRise 0) / (2 * thresholdDensity) =
    2 * thresholdOccupation * (wellRise 0 / phaseTimeWeight thresholdDensity) *
      phaseTimeWeight thresholdDensity
  have ht : phaseTimeWeight thresholdDensity ≠ 0 :=
    (phase_time_weight_pos critical_background).ne'
  field_simp [threshold_density_pos.ne', ht]
  ring

/-- Regulator radial diagonal under (k=tK) and (d=-t^2KS). -/
def resolvedRadialDiagonal (t K S : ℝ) : ℝ :=
  chiRadial (criticalDensity t) + t * K * regulatorGap (criticalDensity t) (t * S)

/-- The radial Schur response per unit detuning, extended to zero detuning. -/
def resolvedRadial (t K S : ℝ) : ℝ :=
  (scaledRadialRest t + K * radialLinear (criticalDensity t) (t * S) +
    t * K^2 * phaseBlock (criticalDensity t) (t * S)) / resolvedRadialDiagonal t K S

/-- The angular Schur response per unit spatial symbol. -/
def resolvedPhase (t S : ℝ) : ℝ :=
  phaseBlock (criticalDensity t) (t * S) / regulatorGap (criticalDensity t) (t * S)

/-- Square of the centered time weight after the odd time difference is retained. -/
def resolvedTimeSq (t K S : ℝ) : ℝ :=
  carrierSinSq (criticalDensity t) * (timeFactor - t^2 * K * S)

theorem resolved_radial_diagonal_eq (t K S : ℝ) :
    radialDiagonal (criticalDensity t) (t * K) (-(t * K) * (t * S)) =
      resolvedRadialDiagonal t K S := by
  rw [radial_diagonal_restore]
  rfl

theorem resolved_radial_from_row {t : ℝ} (K S : ℝ) (ht : t ≠ 0) :
    radialSchur (criticalDensity t) (t * K) (-(t * K) * (t * S)) / t =
      resolvedRadial t K S := by
  unfold radialSchur resolvedRadial
  rw [resolved_radial_diagonal_eq, radial_minor_restore, radial_rest_scaled]
  rw [show t * scaledRadialRest t + t * K * radialLinear (criticalDensity t) (t * S) +
      (t * K)^2 * phaseBlock (criticalDensity t) (t * S) =
    t * (scaledRadialRest t + K * radialLinear (criticalDensity t) (t * S) +
      t * K^2 * phaseBlock (criticalDensity t) (t * S)) by ring]
  rw [mul_div_assoc, mul_div_cancel_left₀ _ ht]

theorem resolved_phase_from_row {t K : ℝ} (S : ℝ) (htk : t * K ≠ 0) :
    phaseSchur (criticalDensity t) (t * K) (-(t * K) * (t * S)) / (t * K) =
      resolvedPhase t S := by
  unfold phaseSchur resolvedPhase
  rw [phase_minor_restore, phase_diagonal_restore]
  by_cases hg : regulatorGap (criticalDensity t) (t * S) = 0
  · simp [hg]
  · obtain ⟨ht, hK⟩ := mul_ne_zero_iff.mp htk
    field_simp [ht, hK, hg]

theorem resolved_radial_at_threshold (K S : ℝ) :
    resolvedRadial 0 K S = homogeneousResponse + K * amplitudeStiffness := by
  unfold resolvedRadial resolvedRadialDiagonal homogeneousResponse amplitudeStiffness
    thresholdDensity
  simp only [zero_mul, add_zero, add_div, mul_div_assoc]

theorem resolved_phase_at_threshold (S : ℝ) : resolvedPhase 0 S = phaseStiffness := by
  unfold resolvedPhase phaseStiffness thresholdDensity regulatorGap
  simp only [zero_mul, sub_zero]

theorem resolved_time_at_threshold (K S : ℝ) :
    resolvedTimeSq 0 K S = phaseTimeWeight thresholdDensity ^ 2 := by
  unfold resolvedTimeSq thresholdDensity
  rw [phase_time_weight_sq critical_background]
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]

/-- Rescaling the determinant after eliminating the regulator gives the same characteristic row. -/
theorem characteristic_after_elimination {t K S : ℝ}
    (hr : resolvedRadialDiagonal t K S ≠ 0)
    (hp : regulatorGap (criticalDensity t) (t * S) ≠ 0) :
    criticalAcoustic t K S =
      resolvedRadialDiagonal t K S * regulatorGap (criticalDensity t) (t * S) *
        (resolvedRadial t K S * resolvedPhase t S - resolvedTimeSq t K S * S) := by
  unfold resolvedRadial resolvedPhase resolvedTimeSq criticalAcoustic
  field_simp [hr, hp]
  unfold resolvedRadialDiagonal
  ring

theorem sound_coefficient_from_responses :
    soundCoefficient = phaseStiffness * homogeneousResponse /
      phaseTimeWeight thresholdDensity ^ 2 := by
  unfold soundCoefficient slowTimeWeight homogeneousResponse phaseStiffness thresholdDensity
  rw [phase_time_weight_sq critical_background]
  have ht : timeFactor ≠ 0 := by norm_num [timeFactor, timeStep]
  field_simp [critical_chi_radial_positive.ne', critical_regulator_stiffness_positive.ne',
    critical_carrier_sine_positive.ne', ht]

theorem quartic_coefficient_from_responses :
    quantumCoefficient = phaseStiffness * amplitudeStiffness /
      phaseTimeWeight thresholdDensity ^ 2 := by
  unfold quantumCoefficient slowTimeWeight amplitudeStiffness phaseStiffness thresholdDensity
  rw [phase_time_weight_sq critical_background]
  have ht : timeFactor ≠ 0 := by norm_num [timeFactor, timeStep]
  field_simp [critical_chi_radial_positive.ne', critical_regulator_stiffness_positive.ne',
    critical_carrier_sine_positive.ne', ht]

end
end C19GrossPitaevskii
