/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.HalflineCapacityBounds.C112PhysicalCompression
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.FourierTransform

/-! The bounded-band representatives of the literal endpoint wavefunctions. -/

@[expose] public section

noncomputable section

namespace C112

open MeasureTheory Set Filter
open scoped FourierTransform ContDiff SchwartzMap

/-- The inverse Plancherel transform agrees almost everywhere with the
ordinary inverse Fourier integral when the input belongs to L¹ and L². -/
theorem inverse_fourier_L2_ae_integral (f : FullLine) (hf : Integrable (fun u => f u)) :
    (fun x => (𝓕⁻ f : FullLine) x) =ᵐ[volume] 𝓕⁻ (fun u => f u) := by
  let L : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := -innerₗ ℝ
  have hL : Continuous (fun p : ℝ × ℝ => L p.1 p.2) := continuous_inner.neg
  have hcontinuous : Continuous (𝓕⁻ (fun u => f u)) :=
    VectorFourier.fourierIntegral_continuous (L := L) Real.continuous_fourierChar hL hf
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕⁻ f : FullLine)).locallyIntegrable (by norm_num))
    hcontinuous.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ : SchwartzMap ℝ ℂ := hs'.toSchwartzMap hg'
  have hdist := congrArg (fun d : 𝓢'(ℝ, ℂ) => d φ)
    (Lp.fourierInv_toTemperedDistribution_eq f)
  rw [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hdist
  have hflip : L.flip = L := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change - inner ℝ y x = -inner ℝ x y
    rw [real_inner_comm]
  have hpair : (∫ x, 𝓕⁻ (fun u => f u) x * φ x) =
      ∫ u, f u * 𝓕⁻ (φ : ℝ → ℂ) u := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (ν := (volume : Measure ℝ)) (L := L)
      Real.continuous_fourierChar hL hf φ.integrable
    rw [hflip] at h
    exact h
  calc
    _ = ∫ x, φ x • (𝓕⁻ f : FullLine) x := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change g x • (𝓕⁻ f : FullLine) x = (g x : ℂ) • (𝓕⁻ f : FullLine) x
        rfl
    _ = ∫ u, (𝓕⁻ φ : SchwartzMap ℝ ℂ) u • f u := hdist.symm
    _ = ∫ x, 𝓕⁻ (fun u => f u) x * φ x := by
      rw [hpair]
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by
        change (𝓕⁻ φ : SchwartzMap ℝ ℂ) u • f u = f u * 𝓕⁻ (φ : ℝ → ℂ) u
        have h : ((𝓕⁻ φ : SchwartzMap ℝ ℂ) : ℝ → ℂ) = 𝓕⁻ (φ : ℝ → ℂ) :=
          SchwartzMap.fourierInv_coe φ
        rw [congrFun h u, smul_eq_mul, mul_comm]
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change 𝓕⁻ (fun u => f u) x * (g x : ℂ) = g x • 𝓕⁻ (fun u => f u) x
        rw [Complex.real_smul, mul_comm]

/-- The inverse-Fourier wavefunction on a finite interval is the literal
propagated Fourier integral in the same position convention. -/
theorem positionAt_extendBand_ae (τ a b : ℝ) (f : LineRegion (Ioo a b)) :
    (fun x => positionAt τ (extendRegion _ measurableSet_Ioo f) x) =ᵐ[volume]
      fun x => ∫ u in Ioo a b, Complex.exp ((2 * Real.pi * (u * x) : ℝ) * Complex.I) *
        freePhase τ u * f u := by
  let P := freePropagation τ (extendRegion _ measurableSet_Ioo f)
  let g : ℝ → ℂ := fun u => freePhase τ u * f u
  have hg : IntegrableOn g (Ioo a b) := by
    let μ := (volume : Measure ℝ).restrict (Ioo a b)
    let : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioo]⟩
    have hf := (Lp.memLp f).integrable (by norm_num)
    exact hf.bdd_mul (show AEStronglyMeasurable (freePhase τ) μ by
      apply Continuous.aestronglyMeasurable
      unfold freePhase
      fun_prop) (Eventually.of_forall fun u => (freePhase_norm τ u).le)
  have hP : (fun u => P u) =ᵐ[volume] (Ioo a b).indicator g := by
    filter_upwards [freePropagation_apply_ae τ (extendRegion _ measurableSet_Ioo f),
      extendRegion_apply_ae (Ioo a b) measurableSet_Ioo f] with u hp he
    rw [hp, he]
    by_cases hu : u ∈ Ioo a b <;> simp [hu, g]
  have hPint := (hg.integrable_indicator measurableSet_Ioo).congr hP.symm
  change (fun x => (𝓕⁻ P : FullLine) x) =ᵐ[volume] _
  refine (inverse_fourier_L2_ae_integral P hPint).mono fun x hx => hx.trans ?_
  change 𝓕⁻ (fun u => P u) x =
    ∫ u in Ioo a b, Complex.exp ((2 * Real.pi * (u * x) : ℝ) * Complex.I) * freePhase τ u * f u
  rw [Real.fourierInv_eq', ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [hP] with u hp
  rw [hp, show inner ℝ u x = u * x by simp [RCLike.inner_apply, mul_comm]]
  by_cases hu : u ∈ Ioo a b
  · simp [hu, g, smul_eq_mul, mul_assoc]
  · simp [hu]

end C112

end

end
