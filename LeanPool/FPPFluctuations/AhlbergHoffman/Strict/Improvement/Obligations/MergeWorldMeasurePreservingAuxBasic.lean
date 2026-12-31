/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Auxiliary product-measure lemmas for `mergeWorld_measurePreserving`

Generic statements on product laws. Two independent copies of a product law are combined
coordinatewise by
measure-preserving maps `T k : X × X → X` (`measurePreserving_infinitePi_merge`), and two such maps
on the factors of
a binary product combine to one on the product (`measurePreserving_prod_merge`). The selection rule
"take the first
or the second coordinate" is the special case used for merging worlds (`measurePreserving_select`).
-/

@[expose] public section

open MeasureTheory

namespace AhlbergHoffman.Strict.Improvement

/-- Selecting the first or the second of two independent copies preserves the law. -/
theorem measurePreserving_select {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (p : Prop) [Decidable p] :
    MeasurePreserving (fun a : X × X => if p then a.1 else a.2) (μ.prod μ) μ := by
  by_cases h : p
  · simpa [h] using measurePreserving_fst (μ := μ) (ν := μ)
  · simpa [h] using measurePreserving_snd (μ := μ) (ν := μ)

/-- Coordinatewise combination of two independent copies of a product law by measure-preserving maps
preserves the product law. -/
theorem measurePreserving_infinitePi_merge {K X : Type*} [MeasurableSpace X] (μ : K → Measure X)
    [∀ k, IsProbabilityMeasure (μ k)] (T : K → X × X → X)
    (hT : ∀ k, MeasurePreserving (T k) ((μ k).prod (μ k)) (μ k)) :
    MeasurePreserving (fun z : (K → X) × (K → X) => fun k => T k (z.1 k, z.2 k))
      ((Measure.infinitePi μ).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  classical
  have hmeas : Measurable (fun z : (K → X) × (K → X) => fun k => T k (z.1 k, z.2 k)) :=
    measurable_pi_iff.2 fun k => (hT k).measurable.comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  refine ⟨hmeas, Measure.eq_infinitePi μ fun s t ht => ?_⟩
  have hset : MeasurableSet {w : (s → X) × (s → X) | ∀ k : s, T k (w.1 k, w.2 k) ∈ t k} := by
    have : {w : (s → X) × (s → X) | ∀ k : s, T k (w.1 k, w.2 k) ∈ t k} =
        ⋂ k : s, (fun w : (s → X) × (s → X) => T k (w.1 k, w.2 k)) ⁻¹' t k := by
      ext w; simp
    rw [this]
    exact MeasurableSet.iInter fun k => (hT k).measurable.comp
      (((measurable_pi_apply k).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd)) (ht k k.property)
  rw [Measure.map_apply hmeas (MeasurableSet.pi s.countable_toSet ht)]
  have hpre : (fun z : (K → X) × (K → X) => fun k => T k (z.1 k, z.2 k)) ⁻¹'
      (↑s : Set K).pi t = Prod.map s.restrict s.restrict ⁻¹'
        {w : (s → X) × (s → X) | ∀ k : s, T k (w.1 k, w.2 k) ∈ t k} := by
    ext z
    simp [Set.mem_pi]
  rw [hpre, ← Measure.map_apply (by fun_prop) hset, ← Measure.map_prod_map _ _
    (by fun_prop) (by fun_prop), Measure.infinitePi_map_restrict]
  have hmp := measurePreserving_arrowProdEquivProdArrow X X s (fun k : s => μ k) (fun k : s => μ k)
  have hpre2 : MeasurableEquiv.arrowProdEquivProdArrow X X s ⁻¹'
      {w : (s → X) × (s → X) | ∀ k : s, T k (w.1 k, w.2 k) ∈ t k} =
        Set.univ.pi fun k : s => T k ⁻¹' t k := by
    ext w
    simp [MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow, Set.mem_pi]
  rw [← hmp.measure_preimage hset.nullMeasurableSet, hpre2, Measure.pi_pi]
  rw [← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [(hT k).measure_preimage (ht k k.property).nullMeasurableSet]

/-- Regrouping `((a, b), (c, d))` as `((a, c), (b, d))` preserves the product of four measures. -/
theorem measurePreserving_regroup {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A) (μB : Measure B) (μC : Measure C)
    (μD : Measure D) [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc μB μC μD))
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h5 := MeasurePreserving.symm _ (measurePreserving_prodAssoc μA μC (μB.prod μD))
  exact (h5.comp (h4.comp (h3.comp (h2.comp h1))))

/-- Two measure-preserving selection maps on the factors of a product combine to one on the product.
-/
theorem measurePreserving_prod_merge {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μA : Measure A) (μB : Measure B) [SFinite μA] [SFinite μB] (TA : A × A → A) (TB : B × B → B)
    (hA : MeasurePreserving TA (μA.prod μA) μA) (hB : MeasurePreserving TB (μB.prod μB) μB) :
    MeasurePreserving (fun z : (A × B) × (A × B) => (TA (z.1.1, z.2.1), TB (z.1.2, z.2.2)))
      ((μA.prod μB).prod (μA.prod μB)) (μA.prod μB) :=
  (hA.prod hB).comp (measurePreserving_regroup μA μB μA μB)

end AhlbergHoffman.Strict.Improvement
