/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreserving
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux

/-!
# Helpers for `crossingCost_local`: almost sure statements under merging and under completions

Source: Part V, Sections 4.2, 8.1 and 9.1.

* `ae_ae_merge_of_subset`: an almost sure locality statement of a measurable function for merging
along a region `S`
  gives the one for every larger region `I ⊇ S`. Take independent worlds `x, y, z`: the merge of `x`
  and `y` along `I`
  has the world law and is independent of `z` (`mergeWorld_measurePreserving`), so the statement for
  `S` applies to the
  pair (merge of `x, y`; `z`), and merging that along `S` with `z` is merging `x` with `z` along
  `S`, because the
  merge of `x, y` equals `x` on `S`.
* `ae_ae_comp`: an almost sure statement about pairs of worlds pulls back along a quasi measure
preserving map (the
  completion `completionWorld`, `completionWorld_law`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux

/-- Locality of a measurable function for the merge along `S` is locality for the merge along any `I
⊇ S`.
-/
theorem ae_ae_merge_of_subset
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (U : PrivateField) {Λ : Type} {S I : Set Plane} (hSI : S ⊆ I)
    (ℓ : World U Λ → EReal) :
    letI := worldMeasurableSpace U Λ
    Measurable ℓ →
    (∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), ℓ (mergeWorld S x y) = ℓ x) →
    ∀ᵐ x ∂(worldLaw P U Λ), ∀ᵐ y ∂(worldLaw P U Λ), ℓ (mergeWorld I x y) = ℓ x := by
  intro hℓ h
  let _ := worldMeasurableSpace U Λ
  let := U.sampleMeasurable
  let : ∀ i, IsProbabilityMeasure (U.law i) := U.probability
  have hprob : IsProbabilityMeasure (worldLaw P U Λ) := by
    unfold worldLaw
    infer_instance
  have hmpS := mergeWorld_measurePreserving P F hPF U (Λ := Λ) S
  have hmpI := mergeWorld_measurePreserving P F hPF U (Λ := Λ) I
  have hmS : Measurable (fun z : World U Λ × World U Λ => ℓ (mergeWorld S z.1 z.2)) :=
    hℓ.comp hmpS.measurable
  have hset : MeasurableSet {q : World U Λ × World U Λ | ℓ (mergeWorld S q.1 q.2) = ℓ q.1} :=
    measurableSet_eq_fun hmS (hℓ.comp measurable_fst)
  have hB : ∀ᵐ q ∂((worldLaw P U Λ).prod (worldLaw P U Λ)), ℓ (mergeWorld S q.1 q.2) = ℓ q.1 :=
    (Measure.ae_prod_iff_ae_ae hset).2 h
  have hΘ : QuasiMeasurePreserving
      (Prod.map (fun z : World U Λ × World U Λ => mergeWorld I z.1 z.2) (id : World U Λ →
        World U Λ))
      (((worldLaw P U Λ).prod (worldLaw P U Λ)).prod (worldLaw P U Λ))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap hmpI.quasiMeasurePreserving
      (QuasiMeasurePreserving.id _)
  have hΞ : QuasiMeasurePreserving
      (Prod.map (Prod.fst : World U Λ × World U Λ → World U Λ) (id : World U Λ → World U Λ))
      (((worldLaw P U Λ).prod (worldLaw P U Λ)).prod (worldLaw P U Λ))
      ((worldLaw P U Λ).prod (worldLaw P U Λ)) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap
      (measurePreserving_fst (μ := worldLaw P U Λ) (ν := worldLaw P U Λ)).quasiMeasurePreserving
      (QuasiMeasurePreserving.id _)
  have h1 := hΘ.ae hB
  have h2 := hΞ.ae hB
  have h3 : ∀ᵐ t ∂(((worldLaw P U Λ).prod (worldLaw P U Λ)).prod (worldLaw P U Λ)),
      ℓ (mergeWorld I t.1.1 t.1.2) = ℓ t.1.1 := by
    filter_upwards [h1, h2] with t ht1 ht2
    simp only [Prod.map, id] at ht1 ht2
    rw [WindowQuantitiesLocal.mergeWorld_mergeWorld_left hSI] at ht1
    exact ht1.symm.trans ht2
  have h4 := Measure.ae_ae_of_ae_prod h3
  have h5 : ∀ᵐ q ∂((worldLaw P U Λ).prod (worldLaw P U Λ)), ℓ (mergeWorld I q.1 q.2) = ℓ q.1 := by
    filter_upwards [h4] with q hq
    obtain ⟨_, hz⟩ := hq.exists
    exact hz
  exact Measure.ae_ae_of_ae_prod h5

/-- Almost sure statements about pairs pull back along a quasi measure preserving map. -/
theorem ae_ae_comp {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α}
    {ν : Measure β} {c : α → β} (hc : QuasiMeasurePreserving c μ ν) {Φ : β → β → Prop}
    (h : ∀ᵐ w ∂ν, ∀ᵐ v ∂ν, Φ w v) : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, Φ (c x) (c y) := by
  filter_upwards [hc.ae h] with x hx
  exact hc.ae hx

end AhlbergHoffman.Strict.Improvement.CrossingCostLocalAux
