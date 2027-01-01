/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.CriticalLimit

/-! # The cold Bogoliubov law for an exact live lattice branch -/

@[expose] public section
namespace C19Bogoliubov

open Complex LeanDirac C19Jeans C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

theorem continuous_chi_radial : Continuous chiRadial := by
  unfold chiRadial wellSlope
  fun_prop

theorem continuous_regulator_gap : Continuous (fun p : ℝ × ℝ => regulatorGap p.1 p.2) := by
  unfold regulatorGap regulatorStiffness occupation calibrationWell
  fun_prop

theorem continuous_phase_block : Continuous (fun p : ℝ × ℝ => phaseBlock p.1 p.2) := by
  unfold phaseBlock matterGap regulatorGap matterStiffness regulatorStiffness mixingSquared
    carrierCos restRate occupation calibrationWell
  fun_prop

theorem wave_regulator_gap_limit (ξ : ℝ) :
    Tendsto (fun n => regulatorGap (waveDensity ξ n) (waveSlope ξ n)) atTop
      (𝓝 (regulatorStiffness (criticalDensity 0))) := by
  have h := continuous_regulator_gap.continuousAt.tendsto.comp
    ((wave_density_tendsto ξ).prodMk_nhds (wave_slope_tendsto_zero ξ))
  change Tendsto (fun n => regulatorGap (waveDensity ξ n) (waveSlope ξ n)) atTop
    (𝓝 (regulatorGap (criticalDensity 0) 0)) at h
  simpa only [regulatorGap,sub_zero] using h

theorem wave_phase_block_limit (ξ : ℝ) :
    Tendsto (fun n => phaseBlock (waveDensity ξ n) (waveSlope ξ n)) atTop
      (𝓝 (phaseBlock (criticalDensity 0) 0)) :=
  continuous_phase_block.continuousAt.tendsto.comp
    ((wave_density_tendsto ξ).prodMk_nhds (wave_slope_tendsto_zero ξ))

theorem wave_radial_diagonal_limit (ξ : ℝ) :
    Tendsto (fun n => radialDiagonal (waveDensity ξ n) (periodicSymbol n)
      (-periodicSymbol n*waveSlope ξ n)) atTop (𝓝 (chiRadial (criticalDensity 0))) := by
  have hb := continuous_chi_radial.continuousAt.tendsto.comp (wave_density_tendsto ξ)
  have hs := periodic_symbol_tendsto_zero.mul (wave_regulator_gap_limit ξ)
  have he := hb.add hs
  change Tendsto (fun n => chiRadial (waveDensity ξ n) +
    periodicSymbol n*regulatorGap (waveDensity ξ n) (waveSlope ξ n)) atTop
    (𝓝 (chiRadial (criticalDensity 0)+0*regulatorStiffness (criticalDensity 0))) at he
  simpa only [radial_diagonal_restore,zero_mul,add_zero] using he

theorem wave_minors_positive (ξ : ℝ) :
    ∀ᶠ n in atTop,
      let b := waveDensity ξ n
      let k := periodicSymbol n
      let d := -k*waveSlope ξ n
      0 < radialDiagonal b k d ∧ 0 < phaseDiagonal b k d ∧ 0 < phaseMinor b k d := by
  have hr := (wave_radial_diagonal_limit ξ).eventually (lt_mem_nhds critical_chi_radial_positive)
  have hp := (wave_regulator_gap_limit ξ).eventually
    (lt_mem_nhds critical_regulator_stiffness_positive)
  have hm := (wave_phase_block_limit ξ).eventually (lt_mem_nhds critical_phase_positive)
  filter_upwards [hr,hp,hm] with n hn hpₙ hmₙ
  have hk := periodic_symbol_positive n
  dsimp only
  rw [phase_diagonal_restore,phase_minor_restore]
  exact ⟨hn,mul_pos hk hpₙ,mul_pos (sq_pos_of_pos hk) hmₙ⟩

theorem native_critical_mode {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∃ u,
      LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  have hb := (resolution_tendsto_zero ξ).eventually background_near_critical
  filter_upwards [hb,native_rate_eventual hξ,wave_minors_positive ξ,wave_determinant_zero hξ]
    with n hbn hs hm hd
  have h₁ : -(1/2:ℝ) < -periodicSymbol n*waveSlope ξ n := by nlinarith [hs.2]
  have h₂ : -periodicSymbol n*waveSlope ξ n < 0 := by nlinarith [hs.1]
  exact native_sound_of_root hbn (periodic_spatial_mode n) (axis_ripple_origin (n+3) 1)
    (periodic_symbol_positive n) h₁ h₂ hd hm.1.ne' hm.2.1.ne' hm.2.2.ne'

/-- Angular frequency in the slow units selected by the same resolution as the axis ruler. -/
def slowFrequency (ξ : ℝ) (n : ℕ) : ℝ :=
  measuredFrequency (periodicSymbol n) (waveSlope ξ n) / resolution ξ n

theorem slow_frequency_exact {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    slowFrequency ξ n = Real.sqrt (resolvedSymbol ξ n*criticalRate ξ n)*
      phaseSinc (timeStep*Real.sqrt (periodicSymbol n*waveSlope ξ n)/2) := by
  have ht := resolution_positive hξ n
  have hs : Real.sqrt (periodicSymbol n*waveSlope ξ n) =
      resolution ξ n*Real.sqrt (resolvedSymbol ξ n*criticalRate ξ n) := by
    rw [resolved_symbol_identity hξ.ne',waveSlope,
      show resolution ξ n*resolvedSymbol ξ n*(resolution ξ n*criticalRate ξ n) =
        (resolution ξ n)^2*(resolvedSymbol ξ n*criticalRate ξ n) by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht.le]
  unfold slowFrequency
  rw [frequency_identity]
  nth_rw 1 [hs]
  field_simp [ht.ne']

theorem slow_frequency_converges {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (slowFrequency ξ) atTop (𝓝 (Real.sqrt (limitingSymbol ξ*limitingSlope ξ))) := by
  have h₁ := (resolved_symbol_limit ξ).mul (critical_rate_tendsto ξ)
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp h₁
  have hsmall : Tendsto (fun n => periodicSymbol n*waveSlope ξ n) atTop (𝓝 (0:ℝ)) := by
    simpa using periodic_symbol_tendsto_zero.mul (wave_slope_tendsto_zero ξ)
  have ha : Tendsto (fun n => timeStep*Real.sqrt (periodicSymbol n*waveSlope ξ n)/2) atTop
      (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsmall
    simpa using ((tendsto_const_nhds (x := timeStep)).mul h).div_const (2:ℝ)
  have hf := phaseSinc_continuous_zero.tendsto.comp ha
  have h := hsqrt.mul hf
  simp only [phaseSinc_zero,mul_one,Function.comp_apply] at h
  exact h.congr (fun n => (slow_frequency_exact hξ n).symm)

/-- Squared speed of sound in the resolved ruler and slow carrier clock. -/
def soundSpeedSq : ℝ := 6*soundCoefficient

/-- Fourth-order coefficient in the resolved ruler and slow carrier clock. -/
def dispersionCoefficient : ℝ := 36*quantumCoefficient

/-- The Bogoliubov dispersion resulting from the two-field characteristic equation. -/
def bogoliubovFrequencySq (ξ : ℝ) : ℝ := soundSpeedSq*ξ^2+dispersionCoefficient*ξ^4

theorem bogoliubov_coefficients_positive : 0 < soundSpeedSq ∧ 0 < dispersionCoefficient := by
  unfold soundSpeedSq dispersionCoefficient
  constructor <;> positivity [slow_coefficients_positive.1,slow_coefficients_positive.2]

theorem resolved_frequency_formula (ξ : ℝ) :
    limitingSymbol ξ*limitingSlope ξ = bogoliubovFrequencySq ξ := by
  unfold limitingSlope limitingSymbol bogoliubovFrequencySq soundSpeedSq dispersionCoefficient
  ring

theorem slow_frequency_squared_converges {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun n => (slowFrequency ξ n)^2) atTop (𝓝 (bogoliubovFrequencySq ξ)) := by
  have h := (slow_frequency_converges hξ).pow 2
  have hnon : 0 ≤ limitingSymbol ξ*limitingSlope ξ := by
    unfold limitingSymbol
    positivity [limiting_slope_positive ξ]
  rw [Real.sq_sqrt hnon,resolved_frequency_formula] at h
  exact h

/-- Exact relation between the reported frequency and the observable one-step phase. -/
theorem critical_phase_readout {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop,
      Real.cos (timeStep*(resolution ξ n*slowFrequency ξ n)) =
        (tone (periodicSymbol n) (waveSlope ξ n)).re ∧
      timeStep*(resolution ξ n*slowFrequency ξ n) ∈ Ioo 0 Real.pi := by
  filter_upwards [native_rate_eventual hξ] with n hn
  have h : resolution ξ n*slowFrequency ξ n =
      measuredFrequency (periodicSymbol n) (waveSlope ξ n) := by
    unfold slowFrequency
    field_simp [(resolution_positive hξ n).ne']
  rw [h]
  exact ⟨temporal_phase_cos hn.1 hn.2, positive_principal_phase hn.1 hn.2⟩

/-- Live periodic histories converge in measured squared frequency at each positive fixed resolved
wave number. The spatial pitch is `ξ * √resolution` and the observation time uses the same
slow scaling as the determinant. The identity gives the full limiting quadratic-plus-quartic
curve at finite resolved wave number. -/
theorem bogoliubov_live_limit (ξ : ℝ) (hξ : 0 < ξ) :
    (∀ n, pitch n = ξ*Real.sqrt (resolution ξ n)) ∧
    (∀ᶠ n in atTop, ∃ u, LiveSound (periodicC19Geometry (n+3)) (axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u) ∧
    (∀ᶠ n in atTop, Real.cos (timeStep*(resolution ξ n*slowFrequency ξ n)) =
        (tone (periodicSymbol n) (waveSlope ξ n)).re ∧
      timeStep*(resolution ξ n*slowFrequency ξ n) ∈ Ioo 0 Real.pi) ∧
    Tendsto (fun n => (slowFrequency ξ n)^2) atTop (𝓝 (bogoliubovFrequencySq ξ)) := by
  refine ⟨?_,native_critical_mode hξ,critical_phase_readout hξ,slow_frequency_squared_converges hξ⟩
  intro n
  rw [resolution,Real.sqrt_sq (div_nonneg (pitch_pos n).le hξ.le)]
  field_simp [hξ.ne']

end
end C19Bogoliubov
