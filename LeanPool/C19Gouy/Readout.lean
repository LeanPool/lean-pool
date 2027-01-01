/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Gouy.Native

/-! # Exact central readout and its carrier normalization -/

@[expose] public section

namespace Gouy

open C19Airy Ehrenfest MeasureTheory Stage1Native.SharedAction UnitAddTorus
open scoped Ehrenfest

noncomputable section

/-- The central amplitude divided by its initial amplitude and by the
zero-momentum phase at the same tick. -/
def packetReadout (dt : ℝ) (width : Fin 3 → ℝ) (n : ℕ) : ℂ :=
  (packetAt dt (gaussianSpectrum width) n 0 / carrierRoot dt ^ n) /
    packetAt dt (gaussianSpectrum width) 0 0

/-- The exact Fourier-chart integrand after carrier removal. -/
def chartSignal (dt : ℝ) (width : Fin 3 → ℝ) (n : ℕ) (u : Fin 3 → ℝ) : ℂ :=
  relativeRoot dt u ^ n * (gaussianWeight width (toTorus u) : ℂ)

private theorem zero_site_phase (u : Fin 3 → ℝ) :
    phase (LeanDirac.latticePhase (radians u) (0 : CubicSite)) = 1 := by
  simp [LeanDirac.latticePhase, phase]

/-- The observed amplitude comes from the actual native packet at its central site. -/
theorem central_from_chart (dt : ℝ) (width : Fin 3 → ℝ) (n : ℕ) (_hs : StableStep dt) :
    packetAt dt (gaussianSpectrum width) n 0 / carrierRoot dt ^ n =
      ∫ u, chartSignal dt width n u ∂chartMeasure := by
  rw [chart_packet, ← MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  rw [zero_site_phase, one_mul]
  change (timeRoot dt (energySq (toTorus u)) ^ n *
      (gaussianWeight width (toTorus u) : ℂ)) / carrierRoot dt ^ n = _
  rw [chartSignal, relativeRoot, div_pow, div_mul_eq_mul_div]

/-- The initial central amplitude is the integral of a strictly positive real spectrum. -/
theorem central_at_zero (dt : ℝ) (width : Fin 3 → ℝ) :
    packetAt dt (gaussianSpectrum width) 0 0 =
      ((∫ k : Torus, gaussianWeight width k : ℝ) : ℂ) := by
  rw [packetAt, synthesis_integral, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with k
  have hm : mFourier (0 : CubicSite) k = 1 := by rw [mFourier_zero]; rfl
  rw [hm, one_mul]
  change timeRoot dt (energySq k) ^ 0 * (gaussianWeight width k : ℂ) = _
  simp

/-- The initial on-axis phase reference exists for every width. -/
theorem central_mass_pos (width : Fin 3 → ℝ) : 0 < ∫ k : Torus, gaussianWeight width k := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x := (0 : Torus))
    (continuous_gaussianWeight width)
    ((continuous_gaussianWeight width).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  · exact fun k => (Real.exp_pos _).le
  · exact (Real.exp_pos _).ne'

theorem central_ne_zero (dt : ℝ) (width : Fin 3 → ℝ) :
    packetAt dt (gaussianSpectrum width) 0 0 ≠ 0 := by
  rw [central_at_zero]
  exact Complex.ofReal_ne_zero.mpr (central_mass_pos width).ne'

/-- An exact ratio of integrals for the central native observable. -/
theorem readout_from_chart (dt : ℝ) (width : Fin 3 → ℝ) (n : ℕ) (hs : StableStep dt) :
    packetReadout dt width n =
      (∫ u, chartSignal dt width n u ∂chartMeasure) /
        ∫ u, chartSignal dt width 0 u ∂chartMeasure := by
  unfold packetReadout
  rw [central_from_chart dt width n hs, ← central_from_chart dt width 0 hs, pow_zero, div_one]

end

end Gouy
