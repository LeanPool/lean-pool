/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Weighted substitution along an arc

The measure-theoretic substitution used in §2.3, lines 243–249 of
`literature/source/Hilbert16_PowerLowerBound_Proof.tex`. No measurability of the
extension of the arc outside its parameter set is required.
-/

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace Hilbert16.Analysis

/-- Pushforward form of one-dimensional substitution for a nonnegative time density.
The proof applies the Jacobian formula to each measurable set's indicator. -/
theorem weightedArcSubstitution {E : Type*} [MeasurableSpace E]
    {S : Set ℝ} (hS : MeasurableSet S) (τ : ℝ → ℝ)
    (hτ : ∀ s ∈ S, HasDerivAt τ (deriv τ s) s)
    (hτinj : InjOn τ S) (hτrange : τ '' S = univ)
    (γ c : ℝ → E) (hγ : Measurable γ)
    (hc : AEMeasurable c (volume.restrict S))
    (heq : ∀ s ∈ S, γ (τ s) = c s) (w : ℝ → ℝ) :
    Measure.map γ (volume.withDensity (fun t ↦ ENNReal.ofReal (w t))) =
      Measure.map c ((volume.restrict S).withDensity
        (fun s ↦ ENNReal.ofReal (w (τ s) * |deriv τ s|))) := by
  ext A hA
  rw [Measure.map_apply hγ hA,
    Measure.map_apply_of_aemeasurable
      (hc.mono_ac (withDensity_absolutelyContinuous _ _)) hA,
    withDensity_apply _ (hγ hA),
    withDensity_apply₀ _ (hc.nullMeasurableSet_preimage hA),
    ← lintegral_indicator (hγ hA),
    ← lintegral_indicator₀ (hc.nullMeasurableSet_preimage hA)]
  have hsub := lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun s hs ↦ (hτ s hs).hasDerivWithinAt) hτinj
    ((γ ⁻¹' A).indicator (fun t ↦ ENNReal.ofReal (w t)))
  rw [hτrange, Measure.restrict_univ] at hsub
  rw [hsub]
  apply setLIntegral_congr_fun hS
  intro s hs
  dsimp only
  by_cases ha : c s ∈ A
  · have hb : τ s ∈ γ ⁻¹' A := by simpa [heq s hs] using ha
    rw [indicator_of_mem hb, indicator_of_mem (show s ∈ c ⁻¹' A from ha),
      ENNReal.ofReal_mul' (abs_nonneg _), mul_comm]
  · have hb : τ s ∉ γ ⁻¹' A := by simpa [heq s hs] using ha
    rw [indicator_of_notMem hb, indicator_of_notMem (show s ∉ c ⁻¹' A from ha), mul_zero]

end Hilbert16.Analysis
