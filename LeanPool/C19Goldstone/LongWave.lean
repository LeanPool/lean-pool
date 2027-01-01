/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19Goldstone.ZeroModes

/-! # The exact live acoustic frequencies close their gap on periodic boxes -/

@[expose] public section
namespace C19Goldstone

open C19Jeans C19Bogoliubov C19Core.CoarseGraining LeanDirac Filter Set
open scoped Topology
noncomputable section

/-- The zero-pitch acoustic determinant is the phase block corrected by
the inertia induced by the occupied matter carrier. -/
theorem acoustic_phase_block_identity (b s : ℝ) (hr : radialRest b ≠ 0) :
    radialRest b * acousticLimit b s =
      radialRest b * phaseBlock b s -
        carrierSinSq b * timeFactor * chiRadial b * s * regulatorGap b s := by
  unfold acousticLimit phaseBlock matterGap regulatorGap effectiveInertia
  field_simp [hr]
  ring

/-- Neither limiting acoustic root is a spurious zero of the algebraic
phase-block denominator used to construct its exact eigenvector. -/
theorem limiting_phase_block_nonzero {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hband : s ∈ slowBand ∨ s ∈ fastBand) : phaseBlock seed s ≠ 0 := by
  intro hz
  have he := acoustic_phase_block_identity seed s seed_rest_positive.ne'
  rw [hs.root, hz] at he
  have hreg := regulator_gap_nonzero hband
  have hpos := (bands_positive hband).1
  have hchi := seed_chi_radial_bound
  have hchi0 : 0 < chiRadial seed := lt_trans (by norm_num) hchi
  have hcar := seed_carrier_sine_positive
  have htime : 0 < timeFactor := by norm_num [timeFactor, timeStep]
  have hn : carrierSinSq seed * timeFactor * chiRadial seed * s * regulatorGap seed s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero hcar.ne' htime.ne') hchi0.ne') hpos.ne') hreg
  have he0 : carrierSinSq seed * timeFactor * chiRadial seed * s * regulatorGap seed s = 0 := by
    linarith [he]
  exact hn he0

/-- No division by a vanishing pitch is used in the conclusion. The frequency
is the centered-step phase of the exact live first-variation root. -/
theorem frequency_tendsto_zero {l r s : ℝ} (hs : IsolatedSlope l r s)
    (hl : 0 < l) :
    Tendsto (fun n => measuredFrequency (periodicSymbol n)
      (periodicRoot l r s n)) atTop (𝓝 0) := by
  have h := (acoustic_phase_speed hs hl).mul pitch_tendsto_zero
  have h' : Tendsto (fun n =>
      (measuredFrequency (periodicSymbol n) (periodicRoot l r s n) / pitch n) * pitch n)
      atTop (𝓝 0) := by simpa using h
  apply h'.congr'
  filter_upwards [] with n
  exact div_mul_cancel₀ (measuredFrequency (periodicSymbol n)
    (periodicRoot l r s n)) (pitch_pos n).ne'

/-- Both distinct exact live first-variation branches have zero limiting
frequency on the same occupied orbit. This alone does not identify their
limiting eigenvectors with the two symmetry tangents. -/
theorem two_live_frequencies_close :
    ∃ slow fast : ℝ,
      slow ∈ slowBand ∧ fast ∈ fastBand ∧
      Tendsto (fun n => measuredFrequency (periodicSymbol n)
        (periodicRoot (64 / 1000) (65 / 1000) slow n)) atTop (𝓝 0) ∧
      Tendsto (fun n => measuredFrequency (periodicSymbol n)
        (periodicRoot (2486 / 1000) (2487 / 1000) fast n)) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, ∃ u v,
        LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0 seed
          (periodicSymbol n) (periodicRoot (64 / 1000) (65 / 1000) slow n) u ∧
        LiveSound (periodicC19Geometry (n + 3)) (axisRipple (n + 3) 1) 0 seed
          (periodicSymbol n) (periodicRoot (2486 / 1000) (2487 / 1000) fast n) v) := by
  obtain ⟨slow, hs⟩ := slow_slope_exists
  obtain ⟨fast, hf⟩ := fast_slope_exists
  -- The provider's existential witnesses are not silently substituted for
  -- the slope witnesses here; we build the live histories from these roots.
  refine ⟨slow, fast, hs.interior, hf.interior,
    frequency_tendsto_zero hs (by norm_num),
    frequency_tendsto_zero hf (by norm_num), ?_⟩
  filter_upwards [periodic_root_exact hs, periodic_root_exact hf, periodic_small_symbol]
    with n hslow hfast hk
  obtain ⟨u, hu⟩ := exact_sound (periodic_spatial_mode n) (axis_ripple_origin (n + 3) 1)
    hk (Or.inl hslow.1) hslow.2
  obtain ⟨v, hv⟩ := exact_sound (periodic_spatial_mode n) (axis_ripple_origin (n + 3) 1)
    hk (Or.inr hfast.1) hfast.2
  exact ⟨u, v, hu, hv⟩

end
end C19Goldstone
