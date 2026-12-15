/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Passing the full path likelihood through the observation map

This proves the exact disintegration step in Appendix B. The full-path
absolute-continuity identity is required separately for the physical models.
-/

@[expose] public section

namespace C173.RootDensity

open ProbabilityTheory MeasureTheory Set
open scoped ENNReal

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- The fixed conditional kernel of the reference path given its observation
turns the tilt of the full path law into an observed density. -/
theorem observed_withDensity [StandardBorelSpace Ω] [Nonempty Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    {observe : Ω → Y} (hobserve : Measurable observe)
    {R : Ω → ℝ≥0∞} (hR : Measurable R) :
    (μ.withDensity R).map observe =
      (μ.map observe).withDensity (fun y ↦ ∫⁻ x, R x ∂condDistrib id observe μ y) := by
  ext s hs
  rw [Measure.map_apply hobserve hs, withDensity_apply R (hobserve hs), withDensity_apply _ hs]
  let f : Y × Ω → ℝ≥0∞ := (Prod.fst ⁻¹' s).indicator (fun z ↦ R z.2)
  have hf : Measurable f := (hR.comp measurable_snd).indicator (measurable_fst hs)
  have hcomp :
      (μ.map observe) ⊗ₘ condDistrib id observe μ = μ.map (fun x ↦ (observe x, x)) :=
    compProd_map_condDistrib hobserve.aemeasurable measurable_id.aemeasurable
  have hinner (y : Y) :
      (∫⁻ x, f (y, x) ∂condDistrib id observe μ y) =
        s.indicator (fun v ↦ ∫⁻ x, R x ∂condDistrib id observe μ v) y := by
    by_cases hy : y ∈ s <;> simp [f, hy]
  rw [← lintegral_indicator (hobserve hs), ← lintegral_indicator hs]
  calc
    _ = ∫⁻ x, f (observe x, x) ∂μ := rfl
    _ = ∫⁻ z, f z ∂((μ.map observe) ⊗ₘ condDistrib id observe μ) := by
      rw [hcomp]
      exact (lintegral_map hf (hobserve.prodMk measurable_id)).symm
    _ = _ := by rw [Measure.lintegral_compProd hf]; simp_rw [hinner]

/-- The normalized tilt of the reference conditional path measure. -/
noncomputable def posterior (ν : Measure Ω) (R : Ω → ℝ≥0∞) : Measure Ω :=
  (∫⁻ x, R x ∂ν)⁻¹ • ν.withDensity R

/-- A finite positive observed density normalizes the conditional tilt. -/
theorem posterior_probability (ν : Measure Ω) {R : Ω → ℝ≥0∞}
    (h0 : (∫⁻ x, R x ∂ν) ≠ 0) (htop : (∫⁻ x, R x ∂ν) ≠ ⊤) :
    IsProbabilityMeasure (posterior ν R) := by
  constructor
  rw [posterior, smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 htop]

/-- Bayes's weighted score in (B2), before identifying differentiation
under the fixed observation kernel with the observed numerator. -/
theorem posterior_integral_score (ν : Measure Ω) {R : Ω → ℝ≥0∞}
    (hR : Measurable R) (hfinite : ∀ᵐ x ∂ν, R x < ∞) (T : Ω → ℝ) :
    (∫ x, T x ∂posterior ν R) =
      (∫ x, (R x).toReal * T x ∂ν) / (∫⁻ x, R x ∂ν).toReal := by
  rw [posterior, integral_smul_measure, ENNReal.toReal_inv,
    integral_withDensity_eq_integral_toReal_smul hR hfinite]
  simp only [smul_eq_mul, div_eq_mul_inv, mul_comm]

end C173.RootDensity
