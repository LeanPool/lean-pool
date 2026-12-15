/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187WeakFourier

/-! Compatibility of the inverse L² transform and the Fourier integral. -/

@[expose] public section

open MeasureTheory FourierTransform SchwartzMap
open scoped FourierTransform ContDiff

namespace C187

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "L²ℂ" => Lp (α := X) ℂ 2

/-- On an integrable L² input the inverse Fourier transform has the classical integral
representative. This applies in particular to a finite-volume frequency cutoff. -/
theorem fourierInv_l2_ae_eq_integral (u : L²ℂ) (hu : Integrable u) :
    ((𝓕⁻ u : L²ℂ) : X → ℂ) =ᵐ[volume] 𝓕⁻ (u : X → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp (𝓕⁻ u)).locallyIntegrable (by norm_num)
  · have h1 := memLp_one_iff_integrable.mpr hu
    rw [← Real.Lp.fourierTransformInv_toLp h1]
    exact (Real.Lp.fourierTransformInv h1.toLp).continuous.locallyIntegrable
  intro g hg hgc
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let φ := hg₁.toSchwartzMap hg₂
  have htest := congrArg (fun T : 𝓢'(X, ℂ) ↦ T φ) (Lp.fourierInv_toTemperedDistribution_eq u).symm
  simp only [Lp.toTemperedDistribution_apply, TemperedDistribution.fourierInv_apply,
    smul_eq_mul] at htest
  let v : Lp ℂ 2 (volume : Measure X) := 𝓕⁻ u
  change (∫ ξ : X, φ ξ * v ξ ∂volume) =
    (∫ ξ : X, φ ξ * (𝓕⁻ (u : X → ℂ)) ξ ∂volume)
  dsimp only [v]
  rw [htest]
  have hFlip : (-innerₗ X).flip = -innerₗ X := by
    ext x y
    simp [real_inner_comm]
  have hCont : Continuous (fun p : X × X ↦ (-innerₗ X) p.1 p.2) := by
    change Continuous (fun p : X × X ↦ -inner ℝ p.1 p.2)
    exact continuous_inner.neg
  have hFubini := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (μ := volume) (ν := volume) (L := -innerₗ X) (ContinuousLinearMap.mul ℂ ℂ)
    Real.continuous_fourierChar hCont φ.integrable hu
  rw [hFlip] at hFubini
  have hmul (a b : ℂ) : (ContinuousLinearMap.mul ℂ ℂ) a b = a * b := rfl
  have hIntegral (f : X → ℂ) (x : X) :
      VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ X) f x = 𝓕⁻ f x := by
    rw [Real.fourierInv_eq]
    simp [VectorFourier.fourierIntegral]
  simpa only [SchwartzMap.fourierInv_coe, hmul, hIntegral] using hFubini


end C187

end
