/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # CH central acceptance tilt -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace PathLaws.DL

/-- Auxiliary product identity for Corwin–Hammond Lemma 5.15, p. 40. Lean
derives the marginal of a conditioned product from its section masses.
Positive acceptance gives a probability law. At zero mass both sides are
zero. Identifying the physical exterior laws `B*`, `B′` and the join-vector
acceptance weight is a separate application. -/
theorem ch_central_acceptance_tilt
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {G : Set (Ω × X)} (hG : MeasurableSet G) :
    let a : Ω → ℝ≥0∞ := fun ω => ν ((fun x => (ω, x)) ⁻¹' G)
    let Z : ℝ≥0∞ := (μ.prod ν) G
    Measurable a ∧ Z = ∫⁻ ω, a ω ∂μ ∧
      (cond (μ.prod ν) G).map Prod.fst = μ.withDensity (fun ω => Z⁻¹ * a ω) := by
  let a : Ω → ℝ≥0∞ := fun ω => ν ((fun x => (ω, x)) ⁻¹' G)
  let Z : ℝ≥0∞ := (μ.prod ν) G
  change Measurable a ∧ Z = ∫⁻ ω, a ω ∂μ ∧
    (cond (μ.prod ν) G).map Prod.fst = μ.withDensity (fun ω => Z⁻¹ * a ω)
  have ha : Measurable a := measurable_measure_prodMk_left hG
  have hZ : Z = ∫⁻ ω, a ω ∂μ := by
    simp only [Z, Measure.prod_apply hG]
    rfl
  refine ⟨ha, hZ, ?_⟩
  apply Measure.ext
  intro E hE
  have hGE := hG.inter (measurable_fst hE)
  rw [Measure.map_apply measurable_fst hE, cond_apply hG]
  change Z⁻¹ * (μ.prod ν) (G ∩ Prod.fst ⁻¹' E) =
    (μ.withDensity (fun ω => Z⁻¹ * a ω)) E
  rw [Measure.prod_apply hGE, withDensity_apply _ hE, ← lintegral_indicator hE,
    ← lintegral_const_mul Z⁻¹ (measurable_measure_prodMk_left hGE)]
  apply lintegral_congr
  intro ω
  by_cases hω : ω ∈ E
  · have heq : Prod.mk ω ⁻¹' (G ∩ Prod.fst ⁻¹' E) = Prod.mk ω ⁻¹' G := by
      ext x
      simp [hω]
    rw [heq, indicator_of_mem hω]
  · have hempty : Prod.mk ω ⁻¹' (G ∩ Prod.fst ⁻¹' E) = ∅ := by
      ext x
      simp [hω]
    simp [hempty, indicator_of_notMem hω]

end PathLaws.DL
