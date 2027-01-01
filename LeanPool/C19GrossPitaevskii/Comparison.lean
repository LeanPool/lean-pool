/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.CriticalResponse
public import LeanPool.C19GrossPitaevskii.ScalarModel
public import LeanPool.C19Bogoliubov.Bogoliubov

/-! # Same-readout dispersion test against the native Bogoliubov limit -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Filter LeanDirac Set
open scoped Topology
noncomputable section

/-- The axis Laplacian coefficient fixed by the live phase row and principal clock. -/
def phaseGradient : ℝ := 6 * phaseStiffness / phaseTimeWeight thresholdDensity

/-- The axis Laplacian coefficient in the amplitude row on the same ruler and clock. -/
def amplitudeGradient : ℝ := 6 * amplitudeStiffness / phaseTimeWeight thresholdDensity

theorem phase_gradient_pos : 0 < phaseGradient := by
  unfold phaseGradient
  exact div_pos (mul_pos (by norm_num) phase_stiffness_pos)
    (phase_time_weight_pos critical_background)

theorem phase_gradient_lt_amplitude : phaseGradient < amplitudeGradient := by
  unfold phaseGradient amplitudeGradient
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left phase_stiffness_lt_amplitude (by norm_num))
    (phase_time_weight_pos critical_background)

/-- Scalar prediction with density slope and gradient fixed before consulting the spectrum. -/
def scalarPrediction (ξ : ℝ) : ℝ :=
  cubicDispersion phaseGradient scaledCoupling thresholdOccupation ξ

theorem sound_matches :
    soundSpeedSq = 2 * phaseGradient * scaledCoupling * thresholdOccupation := by
  rw [soundSpeedSq, sound_coefficient_from_responses, homogeneous_response_from_density_shift]
  unfold phaseGradient
  have ht := (phase_time_weight_pos critical_background).ne'
  change phaseTimeWeight thresholdDensity ≠ 0 at ht
  field_simp [ht]

theorem native_quartic_from_two_gradients :
    dispersionCoefficient = phaseGradient * amplitudeGradient := by
  rw [dispersionCoefficient, quartic_coefficient_from_responses]
  unfold phaseGradient amplitudeGradient
  ring

theorem cubic_quartic_lt_native : phaseGradient ^ 2 < dispersionCoefficient := by
  rw [native_quartic_from_two_gradients, pow_two]
  exact mul_lt_mul_of_pos_left phase_gradient_lt_amplitude phase_gradient_pos

/-- The strict gap comes entirely from the live amplitude gradient response. -/
theorem same_readout_dispersion_gap (ξ : ℝ) :
    bogoliubovFrequencySq ξ - scalarPrediction ξ =
      (dispersionCoefficient - phaseGradient^2) * ξ^4 := by
  rw [scalarPrediction, cubic_dispersion_expanded, bogoliubovFrequencySq, sound_matches]
  ring

theorem cubic_underpredicts_at_every_nonzero_wave {ξ : ℝ} (hξ : ξ ≠ 0) :
    scalarPrediction ξ < bogoliubovFrequencySq ξ := by
  apply sub_pos.mp
  rw [same_readout_dispersion_gap]
  exact mul_pos (sub_pos.mpr cubic_quartic_lt_native)
    (show 0 < ξ^4 by rw [show ξ^4 = (ξ^2)^2 by ring]; exact pow_pos (sq_pos_of_ne_zero hξ) 2)

theorem no_coupling_retune_matches_two_positive_waves {g x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    ¬ (cubicDispersion phaseGradient g thresholdOccupation x = bogoliubovFrequencySq x ∧
      cubicDispersion phaseGradient g thresholdOccupation y = bogoliubovFrequencySq y) := by
  intro h
  have perWave (ξ : ℝ) (hξ : 0 < ξ)
      (hm : cubicDispersion phaseGradient g thresholdOccupation ξ = bogoliubovFrequencySq ξ) :
      2 * phaseGradient * g * thresholdOccupation + phaseGradient^2 * ξ^2 =
        soundSpeedSq + dispersionCoefficient * ξ^2 := by
    rw [cubic_dispersion_expanded, bogoliubovFrequencySq] at hm
    apply mul_right_cancel₀ (pow_ne_zero 2 hξ.ne')
    linear_combination hm
  have h₁ := perWave x hx h.1
  have h₂ := perWave y hy h.2
  have hz : (dispersionCoefficient - phaseGradient^2) * (x^2 - y^2) = 0 := by
    linear_combination h₂ - h₁
  have hne : x^2 - y^2 ≠ 0 := by
    intro hg
    have hd : (x - y) * (x + y) = 0 := by linear_combination hg
    exact hxy (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right (add_pos hx hy).ne'))
  exact ((mul_ne_zero (sub_pos.mpr cubic_quartic_lt_native).ne' hne) hz)

/-- Fitting both spectral terms would increase the phase gradient and lower the density shift. -/
theorem spectral_fit_changes_both_observables {α g : ℝ} (hα : 0 ≤ α)
    (hfit : ∀ ξ, cubicDispersion α g thresholdOccupation ξ = bogoliubovFrequencySq ξ) :
    phaseGradient < α ∧ g < scaledCoupling := by
  have h₁ := hfit 1
  have h₂ := hfit 2
  norm_num [cubic_dispersion_expanded, bogoliubovFrequencySq] at h₁ h₂
  have hsq : α^2 = dispersionCoefficient := by linarith
  have hlin : 2 * α * g * thresholdOccupation = soundSpeedSq := by linarith
  have ha : phaseGradient < α := by
    apply lt_of_pow_lt_pow_left₀ 2 hα
    rw [hsq]
    exact cubic_quartic_lt_native
  refine ⟨ha, lt_of_not_ge ?_⟩
  intro hg
  have hαpos := phase_gradient_pos.trans ha
  have hbase : phaseGradient * scaledCoupling < α * scaledCoupling :=
    mul_lt_mul_of_pos_right ha scaled_coupling_positive
  have hincrease : α * scaledCoupling ≤ α * g := mul_le_mul_of_nonneg_left hg hαpos.le
  have hstrict := mul_lt_mul_of_pos_right (hbase.trans_le hincrease) threshold_occupation_pos
  rw [sound_matches] at hlin
  linarith

/-- Positive common clock and ruler scalings preserve the strict mismatch. -/
theorem positive_common_rescaling_preserves_gap {clock ruler ξ : ℝ}
    (hc : 0 < clock) (hr : 0 < ruler) (hξ : ξ ≠ 0) :
    clock^2 * scalarPrediction (ruler * ξ) < clock^2 * bogoliubovFrequencySq (ruler * ξ) :=
  mul_lt_mul_of_pos_left (cubic_underpredicts_at_every_nonzero_wave (mul_ne_zero hr.ne' hξ))
    (sq_pos_of_pos hc)

theorem native_frequency_error_limit {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n => slowFrequency ξ n ^ 2 - scalarPrediction ξ) atTop
      (𝓝 ((dispersionCoefficient - phaseGradient^2) * ξ^4)) := by
  have h := (slow_frequency_squared_converges hξ).sub
    (tendsto_const_nhds (x := scalarPrediction ξ))
  rw [same_readout_dispersion_gap] at h
  exact h

/-- The strict disagreement is realized by actual live finite-grid modes under refinement. -/
theorem live_grid_eventually_above_cubic {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, scalarPrediction ξ < slowFrequency ξ n ^ 2 ∧
      ∃ u, LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  have hp : 0 < (dispersionCoefficient - phaseGradient^2) * ξ^4 :=
    mul_pos (sub_pos.mpr cubic_quartic_lt_native) (pow_pos hξ 4)
  have hs := (native_frequency_error_limit hξ).eventually (lt_mem_nhds hp)
  filter_upwards [hs, native_critical_mode hξ] with n hns hm
  exact ⟨sub_pos.mp hns, hm⟩

/-- Keeping the separately derived amplitude gradient gives this linear two-coordinate product. -/
def twoGradientDispersion (ξ : ℝ) : ℝ :=
  (phaseGradient * ξ^2) * (amplitudeGradient * ξ^2 + 2 * scaledCoupling * thresholdOccupation)

theorem two_gradient_recovers_native (ξ : ℝ) :
    twoGradientDispersion ξ = bogoliubovFrequencySq ξ := by
  rw [bogoliubovFrequencySq, sound_matches, native_quartic_from_two_gradients]
  unfold twoGradientDispersion
  ring

theorem two_gradient_positive_wave {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ω a s, 0 < ω ∧ 0 < a ∧ ω^2 = bogoliubovFrequencySq ξ ∧
      modeRows (phaseGradient * ξ^2)
        (amplitudeGradient * ξ^2 + 2 * scaledCoupling * thresholdOccupation) ω a s := by
  let p := phaseGradient * ξ^2
  let r := amplitudeGradient * ξ^2 + 2 * scaledCoupling * thresholdOccupation
  have hp : 0 < p := mul_pos phase_gradient_pos (pow_pos hξ 2)
  have ha := phase_gradient_pos.trans phase_gradient_lt_amplitude
  have hr : 0 < r := by
    change 0 < amplitudeGradient * ξ^2 + 2 * scaledCoupling * thresholdOccupation
    positivity [ha, scaled_coupling_positive, threshold_occupation_pos]
  let ω := Real.sqrt (p * r)
  have hω : ω^2 = p * r := Real.sq_sqrt (mul_pos hp hr).le
  refine ⟨ω, p, ω, Real.sqrt_pos.mpr (mul_pos hp hr), hp, ?_, mode_from_dispersion hω⟩
  rw [hω, ← two_gradient_recovers_native]
  rfl

end
end C19GrossPitaevskii
