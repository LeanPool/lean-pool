/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Cond
import Mathlib.MeasureTheory.Measure.Prod

/-! The refill law and integration over the coordinates of a hole (pl:3831, pl:4192,
pl:4985–4988, pl:5028). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

variable {ι : Type*}
variable (ν : ι → Measure ℝ≥0) [∀ i, IsProbabilityMeasure (ν i)]

theorem measurePreserving_refill (S : Set ι) :
    MeasurePreserving (fun q : (ι → ℝ≥0) × (ι → ℝ≥0) => refill S q.1 q.2)
      ((Measure.infinitePi ν).prod (Measure.infinitePi ν)) (Measure.infinitePi ν) := by
  classical
  refine ⟨measurable_refill S, Measure.eq_infinitePi ν fun s t ht => ?_⟩
  let sIn := s.filter (· ∈ S)
  let sOut := s.filter (· ∉ S)
  have hsplit : (fun q : (ι → ℝ≥0) × (ι → ℝ≥0) => refill S q.1 q.2) ⁻¹'
      ((↑s : Set ι).pi t) = ((↑sOut : Set ι).pi t) ×ˢ ((↑sIn : Set ι).pi t) := by
    ext q
    change (∀ i ∈ s, refill S q.1 q.2 i ∈ t i) ↔
      (∀ i ∈ sOut, q.1 i ∈ t i) ∧ (∀ i ∈ sIn, q.2 i ∈ t i)
    constructor
    · intro h
      constructor
      · intro i hi
        obtain ⟨his, hiS⟩ := Finset.mem_filter.mp hi
        simpa only [refill_apply_of_notMem _ _ hiS] using h i his
      · intro i hi
        obtain ⟨his, hiS⟩ := Finset.mem_filter.mp hi
        simpa only [refill_apply_of_mem _ _ hiS] using h i his
    · rintro ⟨hout, hin⟩ i hi
      by_cases hiS : i ∈ S
      · rw [refill_apply_of_mem _ _ hiS]
        exact hin i (Finset.mem_filter.mpr ⟨hi, hiS⟩)
      · rw [refill_apply_of_notMem _ _ hiS]
        exact hout i (Finset.mem_filter.mpr ⟨hi, hiS⟩)
  rw [Measure.map_apply (measurable_refill S) (MeasurableSet.pi s.countable_toSet ht),
    hsplit, Measure.prod_prod,
    Measure.infinitePi_pi _ (s := sOut) (fun i hi => ht i (Finset.mem_filter.mp hi).1),
    Measure.infinitePi_pi _ (s := sIn) (fun i hi => ht i (Finset.mem_filter.mp hi).1)]
  exact Finset.prod_filter_not_mul_prod_filter s (· ∈ S) (fun i => ν i (t i))

theorem refill_refill_of_subset {S S' : Set ι} (hSS' : S ⊆ S') (x ξ η : ι → ℝ≥0) :
    refill S (refill S' x ξ) η = refill S' x (refill S ξ η) := by
  funext i
  by_cases hi : i ∈ S
  · rw [refill_apply_of_mem _ _ hi, refill_apply_of_mem _ _ (hSS' hi),
      refill_apply_of_mem _ _ hi]
  · rw [refill_apply_of_notMem _ _ hi]
    by_cases hi' : i ∈ S'
    · rw [refill_apply_of_mem _ _ hi', refill_apply_of_mem _ _ hi',
        refill_apply_of_notMem _ _ hi]
    · rw [refill_apply_of_notMem _ _ hi', refill_apply_of_notMem _ _ hi']

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem condOutside_congr (S : Set ι) (A : Set (ι → ℝ≥0)) {x y : ι → ℝ≥0}
    (h : ∀ i ∉ S, x i = y i) : condOutside ν S A x = condOutside ν S A y := by
  have hrefill (ξ : ι → ℝ≥0) : refill S x ξ = refill S y ξ := by
    funext i
    by_cases hi : i ∈ S
    · simp only [refill_apply_of_mem _ _ hi]
    · simp only [refill_apply_of_notMem _ _ hi, h i hi]
  simp only [condOutside, hrefill]

theorem measurable_condOutside (S : Set ι) {A : Set (ι → ℝ≥0)} (hA : MeasurableSet A) :
    Measurable (condOutside ν S A) :=
  measurable_measure_prodMk_left ((measurable_refill S) hA)

theorem condOutside_le_one (S : Set ι) (A : Set (ι → ℝ≥0)) (x : ι → ℝ≥0) :
    condOutside ν S A x ≤ 1 :=
  prob_le_one

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem condOutside_mono (S : Set ι) {A B : Set (ι → ℝ≥0)} (hAB : A ⊆ B) (x : ι → ℝ≥0) :
    condOutside ν S A x ≤ condOutside ν S B x :=
  measure_mono (preimage_mono hAB)

private theorem found_refill_mem_iff {S : Set ι} {B : Set (ι → ℝ≥0)}
    (hBS : IsDeterminedOutside S B) (x ξ : ι → ℝ≥0) :
    refill S x ξ ∈ B ↔ x ∈ B :=
  hBS _ _ (fun _ hi => refill_apply_of_notMem _ _ hi)

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem condOutside_inter_of_isDeterminedOutside (S : Set ι) (A : Set (ι → ℝ≥0))
    {B : Set (ι → ℝ≥0)} (hBS : IsDeterminedOutside S B) (x : ι → ℝ≥0) :
    condOutside ν S (A ∩ B) x = B.indicator (fun _ => condOutside ν S A x) x := by
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    simp only [condOutside, mem_inter_iff, found_refill_mem_iff hBS, hx, and_true]
  · rw [indicator_of_notMem hx]
    simp only [condOutside, mem_inter_iff, found_refill_mem_iff hBS, hx, and_false,
      ofPred_false, measure_empty]

theorem condOutside_eq_indicator_of_isDeterminedOutside (S : Set ι) {B : Set (ι → ℝ≥0)}
    (hBS : IsDeterminedOutside S B) (x : ι → ℝ≥0) :
    condOutside ν S B x = B.indicator 1 x := by
  have h := condOutside_inter_of_isDeterminedOutside ν S univ hBS x
  rw [univ_inter] at h
  have huniv : condOutside ν S univ x = 1 := by
    simp only [condOutside, mem_univ, ofPred_true, measure_univ]
  rw [huniv] at h
  by_cases hx : x ∈ B
  · simpa only [indicator_of_mem hx, Pi.one_apply] using h
  · simpa only [indicator_of_notMem hx] using h

theorem lintegral_condOutside (S : Set ι) {A : Set (ι → ℝ≥0)} (hA : MeasurableSet A) :
    ∫⁻ x, condOutside ν S A x ∂Measure.infinitePi ν = Measure.infinitePi ν A := by
  have hrefill := measurePreserving_refill ν S
  calc
    _ = _ := (Measure.prod_apply (hrefill.measurable hA)).symm
    _ = _ := hrefill.measure_preimage hA.nullMeasurableSet

theorem setLIntegral_condOutside (S : Set ι) {A B : Set (ι → ℝ≥0)} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBS : IsDeterminedOutside S B) :
    ∫⁻ x in B, condOutside ν S A x ∂Measure.infinitePi ν = Measure.infinitePi ν (A ∩ B) := by
  rw [← lintegral_indicator hB, ← lintegral_condOutside ν S (hA.inter hB)]
  apply lintegral_congr
  intro x
  rw [condOutside_inter_of_isDeterminedOutside ν S A hBS]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

theorem condOutside_tower {S S' : Set ι} (hSS' : S ⊆ S') {A : Set (ι → ℝ≥0)}
    (hA : MeasurableSet A) (x : ι → ℝ≥0) :
    ∫⁻ ξ, condOutside ν S A (refill S' x ξ) ∂Measure.infinitePi ν = condOutside ν S' A x := by
  let P := Measure.infinitePi ν
  let E : Set (ι → ℝ≥0) := {ξ | refill S' x ξ ∈ A}
  have hE : MeasurableSet E := ((measurable_refill S').comp measurable_prodMk_left) hA
  have h := measurePreserving_refill ν S
  change (∫⁻ ξ, P {η | refill S (refill S' x ξ) η ∈ A} ∂P) = P E
  calc
    _ = P.prod P ((fun q => refill S q.1 q.2) ⁻¹' E) := by
      rw [Measure.prod_apply (h.measurable hE)]
      apply lintegral_congr
      intro ξ
      congr 1
      ext η
      exact show refill S (refill S' x ξ) η ∈ A ↔ refill S' x (refill S ξ η) ∈ A by
        rw [refill_refill_of_subset hSS']
    _ = P E := h.measure_preimage hE.nullMeasurableSet

omit [∀ i, IsProbabilityMeasure (ν i)] in
theorem condOutsideLIntegral_indicator (S : Set ι) {A : Set (ι → ℝ≥0)} (hA : MeasurableSet A)
    (x : ι → ℝ≥0) :
    condOutsideLIntegral ν S (A.indicator 1) x = condOutside ν S A x := by
  have h := (measurable_refill S).comp (measurable_prodMk_left (x := x))
  have hone : (fun _ : (ι → ℝ≥0) => (1 : ℝ≥0∞)) = 1 := by
    funext ξ
    rw [Pi.one_apply]
  have hpre :
      ((fun q : (ι → ℝ≥0) × (ι → ℝ≥0) => refill S q.1 q.2) ∘ Prod.mk x) ⁻¹' A =
        {ξ | refill S x ξ ∈ A} := by
    ext ξ
    rfl
  simpa only [condOutsideLIntegral, condOutside, one_mul, hone, Function.comp_apply, hpre] using
    (lintegral_indicator_const_comp (μ := Measure.infinitePi ν) h hA 1)

theorem lintegral_condOutsideLIntegral (S : Set ι) {f : (ι → ℝ≥0) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, condOutsideLIntegral ν S f x ∂Measure.infinitePi ν =
      ∫⁻ x, f x ∂Measure.infinitePi ν := by
  have h := measurePreserving_refill ν S
  calc
    _ = ∫⁻ q, f (refill S q.1 q.2) ∂(Measure.infinitePi ν).prod (Measure.infinitePi ν) :=
      (lintegral_prod _ (hf.comp h.measurable).aemeasurable).symm
    _ = _ := h.lintegral_comp hf

theorem ae_ae_refill (S : Set ι) {p : (ι → ℝ≥0) → Prop}
    (h : ∀ᵐ x ∂Measure.infinitePi ν, p x) :
    ∀ᵐ x ∂Measure.infinitePi ν, ∀ᵐ ξ ∂Measure.infinitePi ν, p (refill S x ξ) := by
  have hrefill := measurePreserving_refill ν S
  apply Measure.ae_ae_of_ae_prod (p := fun q => p (refill S q.1 q.2))
  exact ae_of_ae_map hrefill.measurable.aemeasurable (hrefill.map_eq.symm ▸ h)

theorem measurable_condOutsideLIntegral (S : Set ι) {f : (ι → ℝ≥0) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (condOutsideLIntegral ν S f) :=
  (hf.comp (measurable_refill S)).lintegral_prod_right'

end FPPCurvature
