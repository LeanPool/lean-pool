/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability

/-! # CH conditional gaussian mixture -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.10 uses a two-step conditional law for the observed
bridge pieces and the midpoint vector. This Lean derivation integrates the
section estimates with their acceptance weights. -/
theorem ch_cond_prod_event_le_of_section_cond
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) {E : Set X} (hE : MeasurableSet E)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞)
    (h : ∀ᵐ ω ∂μ, cond ν ((fun x => (ω, x)) ⁻¹' G) E ≤ ε) :
    cond (μ.prod ν) G (Prod.snd ⁻¹' E) ≤ ε := by
  -- Convert each conditional estimate into an acceptance-weighted estimate.
  have hsection : ∀ᵐ ω ∂μ,
      ν (((fun x => (ω, x)) ⁻¹' G) ∩ E) ≤
        ε * ν ((fun x => (ω, x)) ⁻¹' G) := by
    filter_upwards [h] with ω hω
    have hs : MeasurableSet ((fun x => (ω, x)) ⁻¹' G) :=
      measurable_prodMk_left hG
    by_cases hz : ν ((fun x => (ω, x)) ⁻¹' G) = 0
    · simp [measure_inter_null_of_null_left _ hz, hz]
    · rw [← cond_mul_eq_inter hs E ν]
      exact mul_le_mul_left hω _
  -- Integrate the sections, preserving their acceptance weights.
  have hmass : (μ.prod ν) (G ∩ Prod.snd ⁻¹' E) ≤ ε * (μ.prod ν) G := by
    rw [Measure.prod_apply (hG.inter (measurable_snd hE)), Measure.prod_apply hG]
    calc
      _ ≤ ∫⁻ ω, ε * ν ((fun x => (ω, x)) ⁻¹' G) ∂μ := by
        apply lintegral_mono_ae
        simpa only [preimage_inter, preimage_preimage, Function.comp_def,
          preimage_id'] using hsection
      _ = _ := lintegral_const_mul' ε _ hε
  -- Normalize by the total acceptance mass, including its zero case.
  by_cases hz : (μ.prod ν) G = 0
  · rw [cond_apply hG, hz]
    have hi : (μ.prod ν) (G ∩ Prod.snd ⁻¹' E) = 0 :=
      measure_inter_null_of_null_left _ hz
    simp [hi]
  · rw [cond_apply hG]
    calc
      _ ≤ ((μ.prod ν) G)⁻¹ * (ε * (μ.prod ν) G) := mul_le_mul_right hmass _
      _ = ε := by
        rw [← mul_assoc, mul_comm ((μ.prod ν) G)⁻¹ ε, mul_assoc,
          ENNReal.inv_mul_cancel hz (measure_ne_top _ _), mul_one]

end PathLaws.DL
