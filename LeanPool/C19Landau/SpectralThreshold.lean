/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Bogoliubov.Bogoliubov

/-! # Landau phase-speed threshold on the occupied resolved branch -/

@[expose] public section

namespace C19Landau

open C19Bogoliubov Filter Set
open scoped Topology

noncomputable section

/-- The positive-frequency branch of the action-derived resolved dispersion. -/
def resolvedFrequency (ξ : ℝ) : ℝ := Real.sqrt (bogoliubovFrequencySq ξ)

/-- An inhabitant compares its slow-clock phase frequency to its resolved
neighboring phase pitch. The ratio is defined only at positive pitch. -/
def resolvedSpeed (ξ : ℝ) : ℝ := resolvedFrequency ξ / ξ

/-- This value is defined by the occupied action's acoustic coefficient. -/
def criticalSpeed : ℝ := Real.sqrt soundSpeedSq

theorem critical_speed_positive : 0 < criticalSpeed :=
  Real.sqrt_pos.mpr bogoliubov_coefficients_positive.1

/-- The native quadratic-plus-quartic curve factors by wave number squared. -/
theorem resolved_frequency_factor (ξ : ℝ) :
    bogoliubovFrequencySq ξ =
      ξ^2 * (soundSpeedSq + dispersionCoefficient*ξ^2) := by
  unfold bogoliubovFrequencySq
  ring

/-- The phase-speed law follows from the existing live two-field spectrum. -/
theorem resolved_speed_formula {ξ : ℝ} (hξ : 0 < ξ) :
    resolvedSpeed ξ =
      Real.sqrt (soundSpeedSq + dispersionCoefficient*ξ^2) := by
  unfold resolvedSpeed resolvedFrequency
  rw [resolved_frequency_factor, Real.sqrt_mul (sq_nonneg ξ)]
  rw [Real.sqrt_sq hξ.le]
  field_simp [hξ.ne']

/-- Every strictly positive resolved pitch has speed above the acoustic
threshold; the quartic term was already derived, not supplied here. -/
theorem resolved_speed_strict {ξ : ℝ} (hξ : 0 < ξ) :
    criticalSpeed < resolvedSpeed ξ := by
  rw [resolved_speed_formula hξ]
  unfold criticalSpeed
  apply Real.sqrt_lt_sqrt bogoliubov_coefficients_positive.1.le
  have hd := bogoliubov_coefficients_positive.2
  nlinarith [sq_pos_of_pos hξ]

/-- The sharp value is approached by positive, increasingly long waves. -/
theorem resolved_speed_tendsto :
    Tendsto resolvedSpeed (𝓝[>] (0 : ℝ)) (𝓝 criticalSpeed) := by
  have hc : Continuous (fun ξ : ℝ =>
      Real.sqrt (soundSpeedSq + dispersionCoefficient*ξ^2)) := by fun_prop
  have ht : Tendsto (fun ξ : ℝ =>
      Real.sqrt (soundSpeedSq + dispersionCoefficient*ξ^2))
      (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt (soundSpeedSq + dispersionCoefficient*(0:ℝ)^2))) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have he : resolvedSpeed =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ξ : ℝ => Real.sqrt (soundSpeedSq + dispersionCoefficient*ξ^2)) := by
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact resolved_speed_formula hξ
  have htarget : Real.sqrt (soundSpeedSq + dispersionCoefficient*(0:ℝ)^2) =
      criticalSpeed := by simp [criticalSpeed]
  rw [htarget] at ht
  exact ht.congr' he.symm

/-- The Landau spectral value is the greatest lower bound of all positive
resolved phase speeds on this prepared branch. -/
theorem critical_speed_is_glb (b : ℝ) :
    (∀ ξ : ℝ, 0 < ξ → b ≤ resolvedSpeed ξ) ↔ b ≤ criticalSpeed := by
  constructor
  · intro hb
    have hnear : ∀ᶠ ξ : ℝ in 𝓝[>] (0 : ℝ), b ≤ resolvedSpeed ξ := by
      filter_upwards [self_mem_nhdsWithin] with ξ hξ
      exact hb ξ hξ
    exact ge_of_tendsto resolved_speed_tendsto hnear
  · intro hb ξ hξ
    exact hb.trans (resolved_speed_strict hξ).le

end

end C19Landau
