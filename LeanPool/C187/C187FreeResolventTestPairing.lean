/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Weak test-function pairing for the free resolvent -/

@[expose] public section

open MeasureTheory Real FourierTransform
open scoped FourierTransform SchwartzMap Convolution

namespace C187

/-- An integrable convolution kernel has its Fourier-multiplier pairing
on Schwartz tests. Only the test needs to be Schwartz. -/
theorem integral_inner_convolution_schwartz_eq_fourier
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {r : E → ℂ} (hr : Integrable r) (u : 𝓢(E, ℂ)) :
    (∫ x, inner ℂ ((r ⋆[ContinuousLinearMap.mul ℂ ℂ] (u : E → ℂ)) x) (u x)) =
      ∫ ξ, inner ℂ (𝓕 r ξ * 𝓕 u ξ) (𝓕 u ξ) := by
  let c := r ⋆[ContinuousLinearMap.mul ℂ ℂ] (u : E → ℂ)
  have hc : Integrable c := hr.integrable_convolution _ (u.integrable (μ := volume))
  let uhat : 𝓢(E, ℂ) := 𝓕 u
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ)
    (L := innerₗ E) continuous_fourierChar continuous_inner hc (uhat.integrable (μ := volume))
  have hL : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm _ _
  rw [hL] at h
  change (∫ ξ, inner ℂ (𝓕 c ξ) (uhat ξ)) =
    ∫ x, inner ℂ (c x) (𝓕⁻ (uhat : E → ℂ) x) at h
  have h₁ : (∫ ξ, inner ℂ (𝓕 c ξ) (𝓕 u ξ)) = ∫ x, inner ℂ (c x) (u x) := by
    rw [← SchwartzMap.fourierInv_coe] at h
    simpa [uhat] using h
  rw [← h₁]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ ↦ by
    exact congrArg (fun z : ℂ ↦ inner ℂ z (𝓕 u ξ))
      (Real.fourier_mul_convolution_eq hr (u.integrable (μ := volume)) ξ)

end C187
