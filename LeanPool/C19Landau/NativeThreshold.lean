/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Landau.SpectralThreshold

/-! # Finite native occupied modes witnessing the spectral threshold -/

@[expose] public section

namespace C19Landau

open C19Bogoliubov C19Jeans Filter Set
open scoped Topology

noncomputable section

/-- The frequency is the actual centered-step phase readout, divided by
the resolved wave number on the same prepared branch. -/
def nativeSpeed (ξ : ℝ) (n : ℕ) : ℝ := slowFrequency ξ n / ξ

theorem native_speed_converges {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (nativeSpeed ξ) atTop (𝓝 (resolvedSpeed ξ)) := by
  have h := (slow_frequency_converges hξ).div_const ξ
  rw [resolved_frequency_formula ξ] at h
  change Tendsto (fun n => slowFrequency ξ n / ξ) atTop
    (𝓝 (Real.sqrt (bogoliubovFrequencySq ξ) / ξ))
  exact h

/-- Each fixed positive resolved pitch has exact native two-field mode
witnesses with the predicted Landau speed in the refinement limit. -/
theorem live_native_speed_limit {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ᶠ n : ℕ in atTop, ∃ u,
      LiveSound (LeanDirac.periodicC19Geometry (n+3))
        (C19Jeans.axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u) ∧
    Tendsto (nativeSpeed ξ) atTop (𝓝 (resolvedSpeed ξ)) := by
  exact ⟨(bogoliubov_live_limit ξ hξ).2.1, native_speed_converges hξ⟩

/-- The actual native first-variation witnesses eventually lie above the
resolved acoustic speed for any fixed positive wave number. -/
theorem native_live_above_critical {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n : ℕ in atTop,
      criticalSpeed < nativeSpeed ξ n ∧
      ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
        (C19Jeans.axisRipple (n+3) 1) 0
        (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  have hs := (native_speed_converges hξ).eventually
    (lt_mem_nhds (resolved_speed_strict hξ))
  filter_upwards [hs, (bogoliubov_live_limit ξ hξ).2.1] with n hn hw
  exact ⟨hn, hw⟩

/-- A wave number may be chosen after a desired speed tolerance, and then
the exact native occupied witnesses approach the sharp spectral threshold
under refinement. The wave number is fixed before the grid is refined. -/
theorem live_modes_approach_critical {δ : ℝ} (hδ : 0 < δ) :
    ∃ ξ : ℝ, 0 < ξ ∧
      ∀ᶠ n : ℕ in atTop,
        ∃ u, LiveSound (LeanDirac.periodicC19Geometry (n+3))
          (C19Jeans.axisRipple (n+3) 1) 0
          (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u ∧
          criticalSpeed < nativeSpeed ξ n ∧ nativeSpeed ξ n < criticalSpeed+δ := by
  have hex : ∃ ξ : ℝ, 0 < ξ ∧ resolvedSpeed ξ < criticalSpeed+δ := by
    by_contra! h
    have hb : criticalSpeed+δ ≤ criticalSpeed :=
      (critical_speed_is_glb (criticalSpeed+δ)).mp h
    linarith
  obtain ⟨ξ, hξ, hs⟩ := hex
  refine ⟨ξ, hξ, ?_⟩
  have hupper := (native_speed_converges hξ).eventually (gt_mem_nhds hs)
  filter_upwards [native_live_above_critical hξ, hupper] with n hn hu
  obtain ⟨hl, u, hw⟩ := hn
  exact ⟨u, hw, hl, hu⟩

end

end C19Landau
