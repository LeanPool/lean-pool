/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanLorentzInvariance at commit
ba1c66eb7764d62e64ec71a0d7cdf13090886ab1.
The upstream MIT notice is included in LeanPool/C19FreeWaveLorentz.lean.
-/

module

public import LeanPool.LatticeDiracDerivation.Core.VariationalTools
public import LeanPool.C19FreeWaveLorentz.PacketPhase

/-! # Free phase records and a source obstruction for the same action -/

@[expose] public section

namespace LeanLorentz
noncomputable section
open LeanEinstein.V37Substrate BigOperators
open Stage1Native (c19Bond c3RealPair c3Zero c3Add purePsiDirection pureChiDirection)

/-- The difference of the two carrier phases is constant along the
trajectory picked by their own beat. No prescribed light speed occurs. -/
theorem beat_ridge_phase (k₁ k₂ e₁ e₂ : ℝ) (hk : k₁ ≠ k₂) (t : ℝ) :
    let x := ((e₁-e₂)/(k₁-k₂))*t
    k₁*x-e₁*t = k₂*x-e₂*t := by
  dsimp
  field_simp [sub_ne_zero.mpr hk]
  ring

theorem beat_reference_velocity (c m k₁ k₂ e₁ e₂ : ℝ)
    (hk : k₁ ≠ k₂) (he : e₁ + e₂ ≠ 0)
    (h₁ : e₁ ^ 2 = m ^ 2 + c ^ 2 * k₁ ^ 2) (h₂ : e₂ ^ 2 = m ^ 2 + c ^ 2 * k₂ ^ 2) :
    (e₁ - e₂) / (k₁ - k₂) = c ^ 2 * (k₁ + k₂) / (e₁ + e₂) := by
  apply (div_eq_div_iff (sub_ne_zero.mpr hk) he).2
  linear_combination h₁ - h₂

/-- In the narrow band continuum target, the carrier phase accumulated
along its group trajectory is the proper-time rate. Native sampling and
lattice dispersion must be assessed separately. -/
theorem reference_group_clock_rate (c m k e : ℝ)
    (he : e ≠ 0) (hshell : e ^ 2 = m ^ 2 + c ^ 2 * k ^ 2) :
    e-k*(c^2*k/e) = m^2/e := by
  field_simp
  linear_combination hshell

/-- A flat-frequency complex carrier preserves its pointwise envelope.
In the aligned tangent, this supplies no moving source profile. -/
theorem flat_carrier_envelope (a : ℂ) (phase : ℝ) :
    ‖a * wavePhase phase‖ = ‖a‖ := by
  rw [norm_mul, wave_phase_norm, mul_one]

/-- For three live records, a measured local reflector delay may be
subtracted before predicting the third time from the first two. The
prediction removes any common timing offset and leaves the stated
combination of measurement residuals. -/
theorem fringe_range_holdout_residual
    (x₁ x₂ x₃ t₁ t₂ t₃ d₁ d₂ d₃ a b e₁ e₂ e₃ : ℝ)
    (hdist : x₂ ≠ x₁)
    (h₁ : t₁ - d₁ = a + b * x₁ + e₁) (h₂ : t₂ - d₂ = a + b * x₂ + e₂)
    (h₃ : t₃ - d₃ = a + b * x₃ + e₃) :
    (t₃-d₃)-((t₁-d₁)+((t₂-d₂)-(t₁-d₁))/(x₂-x₁)*(x₃-x₁)) =
      e₃-e₁-(e₂-e₁)/(x₂-x₁)*(x₃-x₁) := by
  rw [h₃, h₂, h₁]
  field_simp [sub_ne_zero.mpr hdist]
  ring

/-- The reference forward and reversed Doppler factors multiply to one.
A live Doppler test can use this without solving for a separate gain
for each direction. -/
theorem opposite_doppler_factors (gamma beta : ℝ)
    (h : gamma ^ 2 * (1 - beta ^ 2) = 1) :
    (gamma*(1-beta))*(gamma*(1+beta)) = 1 := by
  linear_combination h

/-- Both transverse matter components may be occupied. χ remains in the
vacuum director subspace at the input layer. -/
def directorClockState (u v c : S → ℂ) : State S :=
  ⟨fun i => ![u i, v i, 0], fun i => ![0, 0, c i]⟩

/-- Test field confined to the first two components. -/
def transverseLightTest (a b : S → ℂ) : S → C3 :=
  fun i => ![a i, b i, 0]

/-- For this native clock ansatz, no spatial profile, phase or independent
second channel in transverse Ψ creates a transverse χ force at the layer. -/
theorem director_clock_no_transverse_emission [Fintype S] (g : C19Lattice S)
    (u v c a b : S → ℂ) :
    Stage1Native.chiEulerLagrangeForce chi0 (directorClockState u v c)
        (c19Bond g) (transverseLightTest a b) -
      LeanEinstein.FlatClock.variationDelta g (directorClockState u v c)
        (pureChiDirection (transverseLightTest a b)) = 0 := by
  simp [Stage1Native.chiEulerLagrangeForce, Stage1Native.lagrangianStateFirstVariation,
    Stage1Native.potentialFirstVariation, Stage1Native.sitePotentialFirstVariation,
    Stage1Native.exteriorAreaBondFirstVariation, Stage1Native.bondAreaDifference,
    Stage1Native.bondAreaFirstVariation, Stage1Native.wedgeFirstVariation,
    LeanEinstein.FlatClock.variationDelta, LeanEinstein.chiSpatialKineticVariation,
    directorClockState, pureChiDirection, transverseLightTest, c19Bond, LeanDirac.c3RealPair,
    LeanDirac.c3Add, LeanDirac.c3Zero, difference, wedge, Fin.sum_univ_three]

/-- The same subspace has zero aligned Ψ force, so its second transverse
matter component does not provide an escape from the emitter obstruction. -/
theorem director_clock_no_aligned_matter [Fintype S] (g : C19Lattice S)
    (u v c z : S → ℂ) :
    Stage1Native.psiEulerLagrangeForce chi0 (directorClockState u v c)
        (c19Bond g) (fun i => ![0, 0, z i]) -
      LeanEinstein.FlatClock.variationDelta g (directorClockState u v c)
        (purePsiDirection (fun i => ![0, 0, z i])) = 0 := by
  simp [Stage1Native.psiEulerLagrangeForce, Stage1Native.lagrangianStateFirstVariation,
    Stage1Native.potentialFirstVariation, Stage1Native.sitePotentialFirstVariation,
    Stage1Native.exteriorAreaBondFirstVariation, Stage1Native.bondAreaDifference,
    Stage1Native.bondAreaFirstVariation, Stage1Native.wedgeFirstVariation,
    LeanEinstein.FlatClock.variationDelta, LeanEinstein.chiSpatialKineticVariation,
    directorClockState, purePsiDirection, c19Bond, LeanDirac.c3RealPair, LeanDirac.c3Add,
    LeanDirac.c3Zero, difference, wedge, Fin.sum_univ_three]

end
end LeanLorentz
