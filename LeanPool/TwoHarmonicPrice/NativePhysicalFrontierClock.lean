/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Averaging deterministic-time bounds over the independent unit-rate clock -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace C201.AppendixB

/-- The actual clock is supported on nonnegative durations. -/
theorem physicalUnitClock_ae_nonneg : ∀ᵐ t ∂expMeasure 1, 0 ≤ t := by
  have h : expMeasure 1 (Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    exact lintegral_exponentialPDF_of_nonpos (le_refl (0 : ℝ))
  have hset : {t : ℝ | ¬0 ≤ t} = Iio 0 := by
    ext t
    exact not_le
  rwa [ae_iff, hset]

private theorem unitClock_density_mul (t : ℝ) :
    (exponentialPDF 1 t).toReal • t =
      (Ioi (0 : ℝ)).indicator (fun x => Real.exp (-x) * x) t := by
  by_cases hp : 0 < t
  · rw [indicator_of_mem hp, exponentialPDF_of_nonneg hp.le,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, one_mul, one_mul]
  by_cases hz : t = 0
  · simp [hz]
  have hn : t < 0 := lt_of_le_of_ne (le_of_not_gt hp) hz
  rw [indicator_of_notMem hp, exponentialPDF_of_neg hn, ENNReal.toReal_zero, zero_smul]

/-- Integrability and the exact first moment of the actual unit-rate exponential. -/
theorem physicalUnitClock_mean :
    Integrable (fun t : ℝ => t) (expMeasure 1) ∧ (∫ t, t ∂expMeasure 1) = 1 := by
  have hpdf : Measurable (exponentialPDF 1) :=
    (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hfinite : ∀ᵐ t ∂(volume : Measure ℝ), exponentialPDF 1 t < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hgamma := Real.GammaIntegral_convergent (show (0 : ℝ) < 2 by norm_num)
  have hpow : (2 : ℝ) - 1 = 1 := by norm_num
  have hg : IntegrableOn (fun x : ℝ => Real.exp (-x) * x) (Ioi 0) := by
    simpa only [hpow, Real.rpow_one] using hgamma
  change
    Integrable (fun t : ℝ => t) (volume.withDensity (exponentialPDF 1)) ∧
      (∫ t : ℝ, t ∂volume.withDensity (exponentialPDF 1)) = 1
  refine ⟨(integrable_withDensity_iff_integrable_smul' hpdf hfinite).2 ?_, ?_⟩
  · simpa only [unitClock_density_mul] using (integrable_indicator_iff measurableSet_Ioi).2 hg
  rw [integral_withDensity_eq_integral_toReal_smul hpdf hfinite]
  simp only [unitClock_density_mul, integral_indicator measurableSet_Ioi]
  have h := Real.Gamma_eq_integral (show (0 : ℝ) < 2 by norm_num)
  rw [hpow] at h
  simp only [Real.rpow_one] at h
  rw [← h, show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
    one_mul]

/-- For a native duration-indexed path law, average a deterministic-time
linear upper bound against the actual exponential clock, retaining the duration
with the path. Local integrability and the nonnegative bound imply joint
integrability with the same coefficient in the upper bound. -/
theorem physicalUnitClock_average_bound {Ω : Type*} [MeasurableSpace Ω] (K : Kernel ℝ Ω)
    [IsMarkovKernel K] {f : ℝ × Ω → ℝ} {c : ℝ} (hf : Measurable f) (hf₀ : ∀ z, 0 ≤ f z)
    (hlocal : ∀ t, 0 ≤ t → Integrable (fun ω => f (t, ω)) (K t))
    (hbound : ∀ t, 0 ≤ t → (∫ ω, f (t, ω) ∂K t) ≤ c * t) :
    Integrable f ((expMeasure 1).compProd K) ∧ (∫ z, f z ∂(expMeasure 1).compProd K) ≤ c := by
  let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let a : ℝ → ℝ := fun t => ∫ ω, f (t, ω) ∂K t
  have ham : StronglyMeasurable a := hf.stronglyMeasurable.integral_kernel_prod_right'
  have hct : Integrable (fun t : ℝ => c * t) (expMeasure 1) :=
    physicalUnitClock_mean.1.const_mul c
  have hai : Integrable a (expMeasure 1) :=
    hct.mono' ham.aestronglyMeasurable <|
      physicalUnitClock_ae_nonneg.mono fun t ht => by
        have ha₀ : 0 ≤ a t := integral_nonneg fun ω => hf₀ (t, ω)
        rw [Real.norm_of_nonneg ha₀]
        exact hbound t ht
  have hnorm : (fun t => ∫ ω, ‖f (t, ω)‖ ∂K t) = a := by
    funext t
    simp only [Real.norm_of_nonneg (hf₀ _), a]
  have hintegrable : Integrable f ((expMeasure 1).compProd K) :=
    (Measure.integrable_compProd_iff hf.aestronglyMeasurable).2
      ⟨physicalUnitClock_ae_nonneg.mono hlocal, hnorm.symm ▸ hai⟩
  refine ⟨hintegrable, ?_⟩
  rw [Measure.integral_compProd hintegrable]
  calc
    (∫ t, a t ∂expMeasure 1) ≤ ∫ t : ℝ, c * t ∂expMeasure 1 :=
      integral_mono_ae hai hct (physicalUnitClock_ae_nonneg.mono hbound)
    _ = c := by rw [integral_const_mul, physicalUnitClock_mean.2, mul_one]

end C201.AppendixB
