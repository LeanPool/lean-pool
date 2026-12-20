/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorFrozenCell

/-! Thin overlap estimate for the actual independent selector and cell sample. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped NNReal BoundedContinuousFunction Topology

namespace C201.AppendixB.Selector
open SpeedChange.OneSided

section
variable {S X : Type*} [MeasurableSpace S] [MeasurableSpace X] {ν : Measure S} {μ : Measure X}
  [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
private theorem int_observable {D G : S × X → ℝ} (hd : Integrable D (ν.prod μ))
    (hm : Measurable G) (hb : ∀ z, |G z| ≤ 1) : Integrable (fun z => D z * G z) (ν.prod μ) := by
  apply hd.mono (hd.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  exact
    ae_of_all _ fun z => by
      rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (G z)]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb z)

theorem thin_overlap_integral {a : S → ℝ} {d : X → ℝ} (ia : Integrable a ν)
    (id : Integrable d μ) (ha : ∀ s, 0 ≤ a s) (hd : ∀ x, 0 ≤ d x) (ma : (∫ s, a s ∂ν) = 1)
    (md : (∫ x, d x ∂μ) = 1) (B : Set S) (hB : MeasurableSet B) {δ : ℝ}
    (mass : (∫ s in B, a s ∂ν) ≤ δ) {F : S × X → ℝ} {G : X → ℝ} (mf : Measurable F)
    (mg : Measurable G) (bf : ∀ z, |F z| ≤ 1) (bg : ∀ x, |G x| ≤ 1)
    (agree : ∀ s, s ∉ B → a s ≠ 0 → ∀ x, F (s, x) = G x) :
    |(∫ z, a z.1 * d z.2 * F z ∂ν.prod μ) - (∫ x, d x * G x ∂μ)| ≤ 2 * δ := by
  have eq : (∫ z, a z.1 * d z.2 * G z.2 ∂ν.prod μ) = (∫ x, d x * G x ∂μ) := by
    simp_rw [mul_assoc]
    rw [integral_prod_mul a (fun x => d x * G x), ma, one_mul]
  have hf := int_observable (ia.mul_prod id) mf bf
  have hg := int_observable (ia.mul_prod id) (mg.comp measurable_snd) (fun z => bg z.2)
  have hi := ((ia.indicator hB).mul_prod id).const_mul 2
  erw [← eq, ← integral_sub hf hg]
  refine (abs_integral_le_integral_abs).trans ((integral_mono (hf.sub hg).abs hi ?_).trans ?_)
  · rintro ⟨s, x⟩
    change |a s * d x * F (s, x) - a s * d x * G x| ≤ 2 * (B.indicator a s * d x)
    by_cases hs : s ∈ B
    · rw [indicator_of_mem hs, ← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (ha s) (hd x)),
        mul_comm (2 : ℝ)]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (ha s) (hd x))
      exact (abs_sub _ _).trans ((add_le_add (bf _) (bg _)).trans (by norm_num))
    rw [indicator_of_notMem hs]
    by_cases hz : a s = 0
    · simp [hz]
    simp [agree s hs hz x]
  · rw [integral_const_mul, integral_prod_mul, integral_indicator hB, md, mul_one]
    exact mul_le_mul_of_nonneg_left mass (by norm_num)

theorem weighted_thin_overlap {ι : Type*} [Fintype ι] (a : ι → S → ℝ) (d : ι → X → ℝ)
    (w : ι → ℝ≥0) (ia : ∀ i, Integrable (a i) ν) (id : ∀ i, Integrable (d i) μ)
    (ha : ∀ i s, 0 ≤ a i s) (hd : ∀ i x, 0 ≤ d i x) (ma : ∀ i, (∫ s, a i s ∂ν) = 1)
    (md : ∀ i, (∫ x, d i x ∂μ) = 1) (mw : ∑ i, (w i : ℝ) = 1) (B : Set S)
    (hB : MeasurableSet B) {δ : ℝ} (mass : ∀ i, (∫ s in B, a i s ∂ν) ≤ δ) (F : S × X → ℝ)
    (G : ι → X → ℝ) (mf : Measurable F) (mg : ∀ i, Measurable (G i)) (bf : ∀ z, |F z| ≤ 1)
    (bg : ∀ i x, |G i x| ≤ 1) (agree : ∀ i s, s ∉ B → a i s ≠ 0 → ∀ x, F (s, x) = G i x) :
    |(∫ z, (∑ i, (w i : ℝ) * a i z.1 * d i z.2) * F z ∂ν.prod μ) -
          (∑ i, (w i : ℝ) * (∫ x, d i x * G i x ∂μ))| ≤
      2 * δ := by
  let H (i : ι) (z : S × X) := a i z.1 * d i z.2 * F z
  have hi (i : ι) : Integrable (H i) (ν.prod μ) :=
    int_observable ((ia i).mul_prod (id i)) mf bf
  have e (z : S × X) : (∑ i, (w i : ℝ) * a i z.1 * d i z.2) * F z = ∑ i, (w i : ℝ) * H i z :=
    by simp only [Finset.sum_mul, H, mul_assoc]
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _), ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, (w i : ℝ) * (2 * δ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [integral_const_mul, ← mul_sub, abs_mul, abs_of_nonneg (w i).coe_nonneg]
      exact
        mul_le_mul_of_nonneg_left
          (thin_overlap_integral (ia i) (id i) (ha i) (hd i) (ma i) (md i) B hB (mass i) mf
            (mg i) bf (bg i) (agree i))
          (w i).2
    _ = _ := by rw [← Finset.sum_mul, mw, one_mul]

end

/-- Reorder the actual four factors without changing the Brownian sample or lag. -/
def assemble {S X Y U : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] : S × ((X × Y) × U) ≃ᵐ (X × (S × Y)) × U :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl Y)).trans
          MeasurableEquiv.prodAssoc))
      (MeasurableEquiv.refl U)))

theorem assemble_preserves {S X Y U : Type*} [MeasurableSpace S] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace U] (ν : Measure S) (η : Measure X) (β : Measure Y)
    (lag : Measure U) [SFinite ν] [SFinite η] [SFinite β] [SFinite lag] :
    MeasurePreserving assemble (ν.prod ((η.prod β).prod lag))
      ((η.prod (ν.prod β)).prod lag) := by
  have h₁ :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc
      (measurePreserving_prodAssoc ν (η.prod β) lag)
  have h₂ :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc ν η β)
  have h₃ := (Measure.measurePreserving_swap (μ := ν) (ν := η)).prod (MeasurePreserving.id β)
  have h₄ := measurePreserving_prodAssoc η ν β
  exact (((h₄.comp (h₃.comp h₂)).prod (MeasurePreserving.id lag)).comp h₁)

end C201.AppendixB.Selector
