/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanKleinGordonDerivation. -/
module

public import LeanPool.KleinGordonDerivation.Core.KleinGordon009SchrodingerOperator
public import LeanPool.KleinGordonDerivation.Core.KleinGordon005Operator
public import TauCeti.Analysis.PDE.Schrodinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.PlaneWave

/-! # Independent Fourier and Laplacian endpoints for the native KG history

The native centered update, independently proved sample histories, and normalized
time readout are unchanged. We identify their continuum spectral target with
TauCeti's Laplacian, in Mathlib's cycles-per-unit convention (physical wave
vector = 2πξ). The slow envelope then converges to the Fourier phase symbol of
the imported Schrödinger group, at time rescaled by 6/19.

This is pointwise mode convergence in a sequential scaling, not convergence of
arbitrary L² packets or a new physical assertion. -/

@[expose] public section
noncomputable section
namespace KleinGordonFormal

open Filter
open scoped Topology Laplacian RealInnerProductSpace

/-- The three-dimensional real Fourier space for the spatial multiplier. -/
abbrev FourierSpace := EuclideanSpace ℝ (Fin 3)

/-- Convert an independently specified Fourier coordinate to the native
three Cartesian angular-wave coordinates. -/
def fourierWaveVector (ξ : FourierSpace) : WaveVector :=
  (2 * Real.pi * ξ 0, 2 * Real.pi * ξ 1, 2 * Real.pi * ξ 2)

theorem wave_norm_sq_eq_independent_symbol (ξ : FourierSpace) :
    waveNormSq (fourierWaveVector ξ) = -TauCeti.laplacianSymbol ξ := by
  rw [TauCeti.laplacianSymbol_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [waveNormSq, fourierWaveVector]
  ring

theorem kinetic_sq_eq_independent_symbol (ξ : FourierSpace) :
    modeKineticSq (fourierWaveVector ξ) = -12 * TauCeti.laplacianSymbol ξ := by
  rw [modeKineticSq, c19_speed_squared, wave_norm_sq_eq_independent_symbol]
  ring

theorem limiting_energy_eq_independent_laplacian (ξ : FourierSpace) :
    limitingEnergySq (fourierWaveVector ξ) =
      361 - 12 * TauCeti.laplacianSymbol ξ := by
  rw [limitingEnergySq, c19_speed_squared, wave_norm_sq_eq_independent_symbol]
  norm_num [square, chi0]

/-- Actual exact-native sampled energies converge to the independent
Laplacian symbol; no continuum equation is assumed as a premise. -/
theorem native_sampled_energy_to_independent_target (ξ : FourierSpace) :
    Tendsto (fun h => sampledEnergySq h (fourierWaveVector ξ)) (𝓝[≠] 0)
      (𝓝 (361 - 12 * TauCeti.laplacianSymbol ξ)) := by
  rw [← limiting_energy_eq_independent_laplacian]
  exact sampled_energy_limit (fourierWaveVector ξ)

theorem native_spatial_error_against_independent_target (h : ℝ)
    (ξ : FourierSpace) (hh : h ≠ 0) :
    |refinedEnergySq h (fourierWaveVector ξ) -
        (361 - 12 * TauCeti.laplacianSymbol ξ)| ≤
      h ^ 2 * spatialErrorWeight (fourierWaveVector ξ) := by
  rw [← limiting_energy_eq_independent_laplacian]
  exact spatial_readout_error h (fourierWaveVector ξ) hh

theorem signed_native_dispersion_eq_independent_target (positive : Bool)
    (ξ : FourierSpace) :
    continuumFrequency positive (fourierWaveVector ξ) ^ 2 =
      361 - 12 * TauCeti.laplacianSymbol ξ := by
  rw [continuum_dispersion, limiting_energy_eq_independent_laplacian]

/-- The imported nonnegative square-root symbol agrees with the native
kinetic term in both frequency branches. -/
theorem native_dispersion_independent_sqrt_symbol (positive : Bool)
    (ξ : FourierSpace) :
    continuumFrequency positive (fourierWaveVector ξ) ^ 2 =
      361 + 12 * TauCeti.sqrtNegLaplacianSymbol ξ ^ 2 := by
  rw [TauCeti.sq_sqrtNegLaplacianSymbol,
    signed_native_dispersion_eq_independent_target]
  ring

/-- Real cosine wave readout, with the frequency obtained from actual sampled
native histories. The spatial operator below is the imported Mathlib Laplacian,
not the package-local Cartesian derivative definition. -/
def independentKGReadout (positive : Bool) (ξ : FourierSpace) (t : ℝ)
    (x : FourierSpace) : ℝ :=
  Real.cos (⟪(2 * Real.pi) • ξ, x⟫ -
    continuumFrequency positive (fourierWaveVector ξ) * t)

/-- The independent spatial-coordinate presentation is the existing native
continuum readout on its three Cartesian coordinates. -/
theorem independent_kg_readout_eq_native_wave (positive : Bool)
    (ξ x : FourierSpace) (t : ℝ) :
    independentKGReadout positive ξ t x =
      waveAt 1 0 (fourierWaveVector ξ)
        (continuumFrequency positive (fourierWaveVector ξ)) t (x 0) (x 1) (x 2) := by
  unfold independentKGReadout waveAt fourierWaveVector
  simp [PiLp.inner_apply, Fin.sum_univ_three, inner_smul_left]
  congr 1
  ring

private theorem second_cos_offset (a b x : ℝ) :
    deriv (deriv (fun z : ℝ => Real.cos (a + b * z))) x =
      -b ^ 2 * Real.cos (a + b * x) := by
  simpa [second] using
    (second_affine_cos_sum [()] (fun _ => 1) (fun _ => a)
      (fun _ => b) x)

theorem independent_kg_readout_time (positive : Bool) (ξ x : FourierSpace)
    (t : ℝ) :
    deriv (deriv (fun s => independentKGReadout positive ξ s x)) t =
      -(continuumFrequency positive (fourierWaveVector ξ)) ^ 2 *
        independentKGReadout positive ξ t x := by
  unfold independentKGReadout
  let a := ⟪(2 * Real.pi) • ξ, x⟫
  let ω := continuumFrequency positive (fourierWaveVector ξ)
  change deriv (deriv (fun s : ℝ => Real.cos (a - ω * s))) t =
    -ω ^ 2 * Real.cos (a - ω * t)
  simpa [sub_eq_add_neg, neg_mul, neg_sq] using second_cos_offset a (-ω) t

theorem independent_kg_readout_space (positive : Bool) (ξ x : FourierSpace)
    (t : ℝ) :
    Δ (independentKGReadout positive ξ t) x =
      TauCeti.laplacianSymbol ξ * independentKGReadout positive ξ t x := by
  let ω := continuumFrequency positive (fourierWaveVector ξ)
  let w : FourierSpace := (2 * Real.pi) • ξ
  change Δ (fun z => Real.cos (⟪w, z⟫ - ω * t)) x =
    TauCeti.laplacianSymbol ξ * Real.cos (⟪w, x⟫ - ω * t)
  have heq : (fun z : FourierSpace => Real.cos (⟪w,z⟫ - ω*t)) =
      (fun z => (fun a : ℝ => Real.cos (-ω*t + 1*a)) ⟪w,z⟫) := by
    funext z
    congr 1
    ring
  have hsp := TauCeti.laplacian_comp_inner
    (fun a : ℝ => Real.cos (-ω * t + 1 * a)) w x
  rw [heq, hsp, second_cos_offset]
  have ha : -ω * t + 1 * ⟪w, x⟫ = ⟪w, x⟫ - ω * t := by ring
  rw [ha, TauCeti.laplacianSymbol_apply]
  simp [w, norm_smul, Real.norm_eq_abs, mul_pow, smul_eq_mul]
  ring_nf
  simp

/-- A source-derived nonzero real field solves the imported spatial Laplacian
Klein-Gordon equation; neither the mass nor speed is refitted. -/
theorem native_kg_solves_independent_laplacian (positive : Bool)
    (ξ x : FourierSpace) (t : ℝ) :
    deriv (deriv (fun s => independentKGReadout positive ξ s x)) t -
      12 * Δ (independentKGReadout positive ξ t) x +
      361 * independentKGReadout positive ξ t x = 0 := by
  rw [independent_kg_readout_time, independent_kg_readout_space]
  rw [signed_native_dispersion_eq_independent_target]
  ring

theorem kg_readout_nonzero (positive : Bool) (ξ : FourierSpace) :
    independentKGReadout positive ξ 0 0 = 1 := by
  simp [independentKGReadout]

/-- Slow-envelope frequency derived by native KG rest-phase subtraction
is the negative of the imported Schrödinger phase, with inherited time scale. -/
theorem native_schrodinger_frequency_eq_independent_symbol (ξ : FourierSpace) :
    schrodingerSymbol (fourierWaveVector ξ) =
      -(6 / 19 : ℝ) * TauCeti.laplacianSymbol ξ := by
  rw [schrodingerSymbol, kinetic_sq_eq_independent_symbol]
  norm_num [chi0]; ring

theorem native_slow_envelope_frequency_limit (ξ : FourierSpace) :
    Tendsto (fun h => scaledEnvelopeFrequency h (fourierWaveVector ξ))
      (𝓝[≠] 0) (𝓝 (-(6 / 19 : ℝ) * TauCeti.laplacianSymbol ξ)) := by
  rw [← native_schrodinger_frequency_eq_independent_symbol]
  exact scaled_envelope_tends_to_schrodinger (fourierWaveVector ξ)

theorem native_slow_envelope_error (h : ℝ) (ξ : FourierSpace) (hh : h ≠ 0) :
    |scaledEnvelopeFrequency h (fourierWaveVector ξ) -
        (-(6 / 19 : ℝ) * TauCeti.laplacianSymbol ξ)| ≤
      h ^ 2 * modeKineticSq (fourierWaveVector ξ) ^ 2 / (8 * chi0 ^ 3) := by
  rw [← native_schrodinger_frequency_eq_independent_symbol]
  exact scaled_envelope_error h (fourierWaveVector ξ) hh

/-- The pointwise phase of the prepared low-momentum rest envelope converges
to the actual TauCeti Schrödinger phase multiplier. Its time is inherited,
not chosen to fit data. -/
theorem native_rest_envelope_to_independent_phase (ξ : FourierSpace) (t : ℝ) :
    Tendsto
      (fun h => Complex.exp (((-t * scaledEnvelopeFrequency h
        (fourierWaveVector ξ) : ℝ) : ℂ) * Complex.I))
      (𝓝[≠] 0)
      (𝓝 (TauCeti.phaseSymbol TauCeti.laplacianSymbol ((6 / 19 : ℝ) * t) ξ)) := by
  have hc : Continuous (fun E : ℝ => Complex.exp (((-t * E : ℝ) : ℂ) * Complex.I)) := by
    fun_prop
  have h := hc.continuousAt.tendsto.comp (native_slow_envelope_frequency_limit ξ)
  have heq : TauCeti.phaseSymbol TauCeti.laplacianSymbol ((6 / 19 : ℝ) * t) ξ =
      Complex.exp (((-t * (-(6 / 19 : ℝ) * TauCeti.laplacianSymbol ξ) : ℝ) : ℂ) *
        Complex.I) := by
    rw [TauCeti.phaseSymbol_apply]
    congr 1
    push_cast
    ring
  rw [heq]
  exact h

/-- The non-zero Fourier direction has strictly positive kinetic energy. -/
theorem independent_kinetic_positive_of_nonzero (ξ : FourierSpace) (hξ : ξ ≠ 0) :
    0 < modeKineticSq (fourierWaveVector ξ) := by
  rw [kinetic_sq_eq_independent_symbol, TauCeti.laplacianSymbol_apply]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  rw [show -12 * -(4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) =
      48 * Real.pi ^ 2 * ‖ξ‖ ^ 2 by ring]
  positivity

/-- Non-vacuity: a concrete positive Fourier direction yields an actual exact
native history at each nonzero spacing, a nonzero continuum KG readout, and
positive energy in the imported symbol. -/
theorem independent_native_mode_witness (h : ℝ) (hh : h ≠ 0) :
    ∃ ξ : FourierSpace,
      ξ ≠ 0 ∧
      (∀ phase s, scalarNext chi0 (sampleStep h (fourierWaveVector ξ))
        (mode (scaleWave h (fourierWaveVector ξ)) (phase +
          sampleStep h (fourierWaveVector ξ) * sampledOmega h (fourierWaveVector ξ)))
        (mode (scaleWave h (fourierWaveVector ξ)) phase) s =
        mode (scaleWave h (fourierWaveVector ξ)) (phase -
          sampleStep h (fourierWaveVector ξ) * sampledOmega h (fourierWaveVector ξ)) s) ∧
      independentKGReadout true ξ 0 0 = 1 ∧
      0 < modeKineticSq (fourierWaveVector ξ) := by
  let ξ : FourierSpace := EuclideanSpace.single (0 : Fin 3) 1
  have hξ : ξ ≠ 0 := by
    intro he
    have he' := congrArg (fun x : FourierSpace => x 0) he
    simp [ξ] at he'
  exact ⟨ξ, hξ, (sampled_modes_exact h (fourierWaveVector ξ) hh).1,
    kg_readout_nonzero true ξ, independent_kinetic_positive_of_nonzero ξ hξ⟩

end KleinGordonFormal
end
