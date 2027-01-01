/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19GrossPitaevskii.CriticalResponse
public import LeanPool.C19Bogoliubov.Bogoliubov

/-! # The two distinct spatial responses persist on the actual periodic mode sequence -/

@[expose] public section
namespace C19GrossPitaevskii

open C19Jeans C19Bogoliubov C19Core.CoarseGraining Filter Set
open scoped Topology
noncomputable section

theorem scaled_radial_rest_continuous : Continuous scaledRadialRest := by
  unfold scaledRadialRest criticalDensity occupation calibrationWell wellRise
  fun_prop

theorem radial_linear_continuous : Continuous (fun q : ℝ × ℝ => radialLinear q.1 q.2) := by
  unfold radialLinear regulatorGap regulatorStiffness chiRadial matterGap matterStiffness
    carrierCos restRate occupation calibrationWell wellSlope
  fun_prop

theorem wave_radial_linear_limit (ξ : ℝ) :
    Tendsto (fun n => radialLinear (waveDensity ξ n) (waveSlope ξ n)) atTop
      (𝓝 (radialLinear thresholdDensity 0)) := by
  have hc := radial_linear_continuous.continuousAt (x := (thresholdDensity, 0))
  have hp : Tendsto (fun n => (waveDensity ξ n, waveSlope ξ n)) atTop
      (𝓝 (thresholdDensity, 0)) :=
    (wave_density_tendsto ξ).prodMk_nhds (wave_slope_tendsto_zero ξ)
  have h := hc.tendsto.comp hp
  change Tendsto (fun n => radialLinear (waveDensity ξ n) (waveSlope ξ n)) atTop
    (𝓝 (radialLinear thresholdDensity 0)) at h
  exact h

/-- The finite-grid radial Schur coefficient on the slow scale. -/
def waveRadialResponse (ξ : ℝ) (n : ℕ) : ℝ :=
  radialSchur (waveDensity ξ n) (periodicSymbol n)
    (-periodicSymbol n * waveSlope ξ n) / resolution ξ n

/-- The finite-grid phase Schur coefficient per unit spatial symbol. -/
def wavePhaseResponse (ξ : ℝ) (n : ℕ) : ℝ :=
  phaseSchur (waveDensity ξ n) (periodicSymbol n)
    (-periodicSymbol n * waveSlope ξ n) / periodicSymbol n

theorem wave_radial_response_exact {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    waveRadialResponse ξ n =
      resolvedRadial (resolution ξ n) (resolvedSymbol ξ n) (criticalRate ξ n) := by
  unfold waveRadialResponse waveDensity waveSlope
  rw [resolved_symbol_identity hξ.ne', resolved_radial_from_row _ _ (resolution_positive hξ n).ne']

theorem wave_phase_response_exact {ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    wavePhaseResponse ξ n = resolvedPhase (resolution ξ n) (criticalRate ξ n) := by
  have h : resolution ξ n * resolvedSymbol ξ n ≠ 0 := by
    rw [← resolved_symbol_identity hξ.ne']
    exact (periodic_symbol_positive n).ne'
  unfold wavePhaseResponse waveDensity waveSlope
  rw [resolved_symbol_identity hξ.ne', resolved_phase_from_row _ h]

theorem wave_radial_response_limit {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (waveRadialResponse ξ) atTop
      (𝓝 (homogeneousResponse + limitingSymbol ξ * amplitudeStiffness)) := by
  have ht := resolution_tendsto_zero ξ
  have hk := resolved_symbol_limit ξ
  have hrest := scaled_radial_rest_continuous.continuousAt.tendsto.comp ht
  have hlinear := wave_radial_linear_limit ξ
  have hphase := wave_phase_block_limit ξ
  have hnum := (hrest.add (hk.mul hlinear)).add ((ht.mul (hk.pow 2)).mul hphase)
  have hdiv := hnum.div (wave_radial_diagonal_limit ξ) critical_chi_radial_positive.ne'
  change Tendsto
    (fun n => (scaledRadialRest (resolution ξ n) +
        resolvedSymbol ξ n * radialLinear (waveDensity ξ n) (waveSlope ξ n) +
        resolution ξ n * resolvedSymbol ξ n ^ 2 * phaseBlock (waveDensity ξ n) (waveSlope ξ n)) /
      radialDiagonal (waveDensity ξ n) (periodicSymbol n)
        (-periodicSymbol n * waveSlope ξ n)) atTop
    (𝓝 ((scaledRadialRest 0 + limitingSymbol ξ * radialLinear thresholdDensity 0 +
        0 * limitingSymbol ξ ^ 2 * phaseBlock thresholdDensity 0) / chiRadial thresholdDensity))
    at hdiv
  have hlim : Tendsto
      (fun n => (scaledRadialRest (resolution ξ n) +
          resolvedSymbol ξ n * radialLinear (waveDensity ξ n) (waveSlope ξ n) +
          resolution ξ n * resolvedSymbol ξ n ^ 2 * phaseBlock (waveDensity ξ n) (waveSlope ξ n)) /
        radialDiagonal (waveDensity ξ n) (periodicSymbol n)
          (-periodicSymbol n * waveSlope ξ n)) atTop
      (𝓝 ((scaledRadialRest 0 + limitingSymbol ξ * radialLinear thresholdDensity 0) /
        chiRadial thresholdDensity)) := by
    simpa only [zero_mul, add_zero, thresholdDensity, Function.comp_apply] using hdiv
  rw [add_div, mul_div_assoc, ← homogeneousResponse, ← amplitudeStiffness] at hlim
  refine hlim.congr ?_
  intro n
  rw [wave_radial_response_exact hξ, resolved_symbol_identity hξ.ne', waveDensity, waveSlope,
    resolved_radial_diagonal_eq]
  rfl

theorem wave_phase_response_limit {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (wavePhaseResponse ξ) atTop (𝓝 phaseStiffness) := by
  have hlim := (wave_phase_block_limit ξ).div (wave_regulator_gap_limit ξ)
    critical_regulator_stiffness_positive.ne'
  change Tendsto
    (fun n => phaseBlock (waveDensity ξ n) (waveSlope ξ n) /
      regulatorGap (waveDensity ξ n) (waveSlope ξ n)) atTop (𝓝 phaseStiffness) at hlim
  refine hlim.congr ?_
  intro n
  rw [wave_phase_response_exact hξ]
  rfl

/-- Native density-visible modes continue to carry the distinct radial and phase coefficients. -/
theorem wave_rows_with_strict_spatial_split {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ n in atTop,
      wavePhaseResponse ξ n * limitingSymbol ξ + homogeneousResponse < waveRadialResponse ξ n ∧
      ∃ u,
        LiveSound (LeanDirac.periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0
          (waveDensity ξ n) (periodicSymbol n) (waveSlope ξ n) u := by
  have hk : 0 < limitingSymbol ξ := by unfold limitingSymbol; positivity
  have hs : phaseStiffness * limitingSymbol ξ + homogeneousResponse <
      homogeneousResponse + limitingSymbol ξ * amplitudeStiffness := by
    linarith [mul_lt_mul_of_pos_left phase_stiffness_lt_amplitude hk]
  have hphase := ((wave_phase_response_limit hξ).mul_const (limitingSymbol ξ)).add
    (tendsto_const_nhds (x := homogeneousResponse))
  have hrad := wave_radial_response_limit hξ
  obtain ⟨m, hlm, hmr⟩ := exists_between hs
  filter_upwards [hphase.eventually (gt_mem_nhds hlm), hrad.eventually (lt_mem_nhds hmr),
    native_critical_mode hξ] with n hl hr hmode
  exact ⟨hl.trans hr, hmode⟩

end
end C19GrossPitaevskii
