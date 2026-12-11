/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Independence at the next predictable grid step

A density measurable with respect to the past changes only its marginal;
the fresh increment retains its law and its independence of the past.
This is used before each step of a stopped path-likelihood construction.
-/

@[expose] public section

namespace C173.RootDensity

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- Future events factor against the tilted past with the original future
probability. The density need not be normalized for this identity. -/
theorem withDensity_past_inter_future {Ω : Type*} {mΩ past future : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} {r : Ω → ℝ≥0∞} (hp : past ≤ mΩ) (hf : future ≤ mΩ)
    (hind : Indep past future μ) (hr : Measurable[past] r)
    {A B : Set Ω} (hA : MeasurableSet[past] A) (hB : MeasurableSet[future] B) :
    μ.withDensity r (A ∩ B) = μ.withDensity r A * μ B := by
  have hA' := hp A hA
  have hB' := hf B hB
  let a := A.indicator r
  let b := B.indicator (fun _ : Ω ↦ (1 : ℝ≥0∞))
  have ha : Measurable[past] a := hr.indicator hA
  have hb : Measurable[future] b := measurable_const.indicator hB
  have hprod : (fun x ↦ a x * b x) = (A ∩ B).indicator r := by
    funext x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [a, b, ha, hb]
  have hbInt : (∫⁻ x, b x ∂μ) = μ B := lintegral_indicator_one hB'
  calc
    _ = ∫⁻ x, a x * b x ∂μ := by
      rw [hprod]
      exact (withDensity_apply r (hA'.inter hB')).trans (lintegral_indicator (hA'.inter hB') r).symm
    _ = (∫⁻ x, a x ∂μ) * ∫⁻ x, b x ∂μ :=
      lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hp hf hind ha hb
    _ = _ := by
      rw [hbInt]
      dsimp only [a]
      rw [lintegral_indicator hA', withDensity_apply _ hA']

/-- Under a normalized past tilt the next increment keeps its original law. -/
theorem withDensity_past_future_event {Ω : Type*} {mΩ past future : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} {r : Ω → ℝ≥0∞} (hp : past ≤ mΩ) (hf : future ≤ mΩ)
    (hind : Indep past future μ) (hr : Measurable[past] r)
    (hnormalized : μ.withDensity r univ = 1) {B : Set Ω} (hB : MeasurableSet[future] B) :
    μ.withDensity r B = μ B := by
  simpa only [univ_inter, hnormalized, one_mul] using
    withDensity_past_inter_future hp hf hind hr (A := univ) MeasurableSet.univ hB

/-- All events of a fresh increment remain independent of past events under
a normalized past tilt. This is the interface needed to repeat the existing
one-step predictable Gaussian change-of-measure theorem on a finite grid. -/
theorem indep_withDensity_past {Ω : Type*} {mΩ past future : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} {r : Ω → ℝ≥0∞} (hp : past ≤ mΩ) (hf : future ≤ mΩ)
    (hind : Indep past future μ) (hr : Measurable[past] r)
    (hnormalized : μ.withDensity r univ = 1) :
    Indep past future (μ.withDensity r) := by
  rw [Indep_iff]
  intro A B hA hB
  rw [withDensity_past_inter_future hp hf hind hr hA hB,
    withDensity_past_future_event hp hf hind hr hnormalized hB]

end C173.RootDensity
