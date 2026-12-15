/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Change.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
The product of local changes on disjoint supports, with independent fresh randomization
and each change reading only the input weights outside the other change's support. The
two `ReadsOutside` hypotheses implement the interpretation of `planar.tex`, lines 4499–4501
and 4922, in PF-3 of the upstream `lean/ledger/PLANAR-FINDINGS.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem found_measurePreserving_prod_shuffle
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace
      δ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) (η : Measure δ)
    [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite η] :
    MeasurePreserving (fun q : (α × β) × (γ × δ) => ((q.1.1, q.2.1), (q.1.2, q.2.2)))
      ((μ.prod ν).prod (ρ.prod η)) ((μ.prod ρ).prod (ν.prod η)) := by
  have h₁ := measurePreserving_prodAssoc μ ν (ρ.prod η)
  have h₂ := (MeasurePreserving.id μ).prod
    ((measurePreserving_prodAssoc ν ρ η).symm MeasurableEquiv.prodAssoc)
  have h₃ := (MeasurePreserving.id μ).prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := ρ)).prod (MeasurePreserving.id η))
  have h₄ := (MeasurePreserving.id μ).prod (measurePreserving_prodAssoc ρ ν η)
  have h₅ := (measurePreserving_prodAssoc μ ρ (ν.prod η)).symm MeasurableEquiv.prodAssoc
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

namespace LocalChange

variable {ι : Type*} {ν : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ν i)]
variable {S₁ S₂ : Set ι} {C₁ C₂ : ℝ≥0∞}

private theorem found_measurePreserving_refill_pair (S : Set ι) :
    MeasurePreserving
      (fun q : ((ι → ℝ≥0) × Fresh) × ((ι → ℝ≥0) × Fresh) =>
        (refill S q.2.1 q.1.1, (q.1.2, q.2.2)))
      (((Measure.infinitePi ν).prod freshLaw).prod ((Measure.infinitePi ν).prod freshLaw))
      ((Measure.infinitePi ν).prod (freshLaw.prod freshLaw)) := by
  let P := Measure.infinitePi ν
  have h := (measurePreserving_refill ν S).comp (Measure.measurePreserving_swap (μ := P) (ν := P))
  exact (h.prod (MeasurePreserving.id (freshLaw.prod freshLaw))).comp
    (found_measurePreserving_prod_shuffle P freshLaw P freshLaw)

private theorem found_refill_union (x ξ₁ ξ₂ : ι → ℝ≥0) :
    refill S₁ (refill S₂ x ξ₂) (refill S₁ x ξ₁) =
      refill (S₁ ∪ S₂) x (refill S₁ ξ₂ ξ₁) := by
  funext i
  by_cases hi : i ∈ S₁
  · have hu : i ∈ S₁ ∪ S₂ := Or.inl hi
    simp only [refill_apply_of_mem _ _ hi, refill_apply_of_mem _ _ hu]
  · rw [refill_apply_of_notMem _ _ hi]
    by_cases hj : i ∈ S₂
    · have hu : i ∈ S₁ ∪ S₂ := Or.inr hj
      simp only [refill_apply_of_mem _ _ hj, refill_apply_of_mem _ _ hu,
        refill_apply_of_notMem _ _ hi]
    · have hu : i ∉ S₁ ∪ S₂ := fun h => h.elim hi hj
      simp only [refill_apply_of_notMem _ _ hj, refill_apply_of_notMem _ _ hu]

omit [∀ i, IsProbabilityMeasure (ν i)] in
private theorem found_prod_refill_apply (T₁ : LocalChange ν S₁ C₁) (T₂ : LocalChange ν S₂ C₂)
    (hdisj : Disjoint S₁ S₂) (h₁ : T₁.ReadsOutside S₂) (h₂ : T₂.ReadsOutside S₁)
    (x ξ₁ ξ₂ : ι → ℝ≥0) (u₁ u₂ : Fresh) (i : ι) [Decidable (i ∈ S₁)] :
    (if i ∈ S₁ then T₁.toFun (refill (S₁ ∪ S₂) x (refill S₁ ξ₂ ξ₁), u₁) i
      else T₂.toFun (refill (S₁ ∪ S₂) x (refill S₁ ξ₂ ξ₁), u₂) i) =
      refill S₁ (T₂.toFun (refill S₂ x ξ₂, u₂)) (T₁.toFun (refill S₁ x ξ₁, u₁)) i := by
  by_cases hi : i ∈ S₁
  · rw [ite_eq_left hi, refill_apply_of_mem _ _ hi]
    refine h₁ (refill (S₁ ∪ S₂) x (refill S₁ ξ₂ ξ₁), u₁) (refill S₁ x ξ₁, u₁) rfl ?_ i hi
    intro j hj
    by_cases hj' : j ∈ S₁
    · have hu : j ∈ S₁ ∪ S₂ := Or.inl hj'
      simp only [refill_apply_of_mem _ _ hj', refill_apply_of_mem _ _ hu]
    · have hu : j ∉ S₁ ∪ S₂ := fun h => h.elim hj' hj
      simp only [refill_apply_of_notMem _ _ hj', refill_apply_of_notMem _ _ hu]
  · rw [ite_eq_right hi, refill_apply_of_notMem _ _ hi]
    by_cases hj : i ∈ S₂
    · refine h₂ (refill (S₁ ∪ S₂) x (refill S₁ ξ₂ ξ₁), u₂) (refill S₂ x ξ₂, u₂) rfl ?_ i hj
      intro j hj₁
      by_cases hj₂ : j ∈ S₂
      · have hj' : j ∉ S₁ := fun h => Set.disjoint_left.mp hdisj h hj₂
        have hu : j ∈ S₁ ∪ S₂ := Or.inr hj₂
        simp only [refill_apply_of_mem _ _ hu, refill_apply_of_mem _ _ hj₂,
          refill_apply_of_notMem _ _ hj']
      · have hu : j ∉ S₁ ∪ S₂ := fun h => h.elim hj₁ hj₂
        simp only [refill_apply_of_notMem _ _ hu, refill_apply_of_notMem _ _ hj₂]
    · have hu : i ∉ S₁ ∪ S₂ := fun h => h.elim hi hj
      simp only [T₂.apply_of_notMem _ i hj, refill_apply_of_notMem _ _ hu,
        refill_apply_of_notMem _ _ hj]

private theorem found_prod_cond_map_le (T₁ : LocalChange ν S₁ C₁) (T₂ : LocalChange ν S₂ C₂)
    (hdisj : Disjoint S₁ S₂) (h₁ : T₁.ReadsOutside S₂) (h₂ : T₂.ReadsOutside S₁)
    (x : ι → ℝ≥0) :
    (letI := Classical.propDecidable
     ((Measure.infinitePi ν).prod freshLaw).map
       (fun q i => if i ∈ S₁ then T₁.toFun (refill (S₁ ∪ S₂) x q.1, freshEven q.2) i
         else T₂.toFun (refill (S₁ ∪ S₂) x q.1, freshOdd q.2) i)) ≤
      (C₁ * C₂) • (Measure.infinitePi ν).map (refill (S₁ ∪ S₂) x) := by
  classical
  let P := Measure.infinitePi ν
  let R := P.prod freshLaw
  let B := P.prod (freshLaw.prod freshLaw)
  let f (q : (ι → ℝ≥0) × (Fresh × Fresh)) (i : ι) :=
    if i ∈ S₁ then T₁.toFun (refill (S₁ ∪ S₂) x q.1, q.2.1) i
    else T₂.toFun (refill (S₁ ∪ S₂) x q.1, q.2.2) i
  let g (q : (ι → ℝ≥0) × Fresh) := (q.1, (freshEven q.2, freshOdd q.2))
  let r (q : ((ι → ℝ≥0) × Fresh) × ((ι → ℝ≥0) × Fresh)) :=
    (refill S₁ q.2.1 q.1.1, (q.1.2, q.2.2))
  let a₁ (q : (ι → ℝ≥0) × Fresh) := T₁.toFun (refill S₁ x q.1, q.2)
  let a₂ (q : (ι → ℝ≥0) × Fresh) := T₂.toFun (refill S₂ x q.1, q.2)
  let join (q : (ι → ℝ≥0) × (ι → ℝ≥0)) := refill S₁ q.2 q.1
  have hJoin : Measurable join := (measurable_refill S₁).comp measurable_swap
  have hRefill (s : Set ι) : Measurable (refill s x) :=
    (measurable_refill s).comp measurable_prodMk_left
  have hf : Measurable f := by
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ S₁
    · simpa only [f, ite_eq_left hi, Function.comp_apply] using (T₁.measurable_toFun.comp
        (((hRefill (S₁ ∪ S₂)).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))).eval (a := i)
    · simpa only [f, ite_eq_right hi, Function.comp_apply] using (T₂.measurable_toFun.comp
        (((hRefill (S₁ ∪ S₂)).comp measurable_fst).prodMk
          (measurable_snd.comp measurable_snd))).eval (a := i)
  have ha₁ : Measurable a₁ :=
    T₁.measurable_toFun.comp (((hRefill S₁).comp measurable_fst).prodMk measurable_snd)
  have ha₂ : Measurable a₂ :=
    T₂.measurable_toFun.comp (((hRefill S₂).comp measurable_fst).prodMk measurable_snd)
  have hg : MeasurePreserving g R B :=
    (MeasurePreserving.id P).prod measurePreserving_freshEven_freshOdd
  have hr : MeasurePreserving r (R.prod R) B := found_measurePreserving_refill_pair S₁
  have hPoint : f ∘ r = join ∘ Prod.map a₁ a₂ := by
    funext q i
    exact found_prod_refill_apply T₁ T₂ hdisj h₁ h₂ x q.1.1 q.2.1 q.1.2 q.2.2 i
  have hLaw : R.map (f ∘ g) = ((R.map a₁).prod (R.map a₂)).map join := by
    rw [← Measure.map_map hf hg.measurable, hg.map_eq, ← hr.map_eq,
      Measure.map_map hf hr.measurable, hPoint, ← Measure.map_map hJoin (ha₁.prodMap ha₂),
      ← Measure.map_prod_map _ _ ha₁ ha₂]
  have hRef :
      ((P.map (refill S₁ x)).prod (P.map (refill S₂ x))).map join =
        P.map (refill (S₁ ∪ S₂) x) := by
    have hPointRef : join ∘ Prod.map (refill S₁ x) (refill S₂ x) =
        refill (S₁ ∪ S₂) x ∘ join :=
      funext fun q => found_refill_union x q.1 q.2
    have hJoinLaw : MeasurePreserving join (P.prod P) P :=
      (measurePreserving_refill ν S₁).comp Measure.measurePreserving_swap
    rw [Measure.map_prod_map _ _ (hRefill S₁) (hRefill S₂),
      Measure.map_map hJoin ((hRefill S₁).prodMap (hRefill S₂)), hPointRef,
      ← Measure.map_map (hRefill (S₁ ∪ S₂)) hJoin, hJoinLaw.map_eq]
  change R.map (f ∘ g) ≤ _
  rw [hLaw]
  calc
    _ ≤ (((C₁ • P.map (refill S₁ x)).prod (C₂ • P.map (refill S₂ x))).map join) :=
      Measure.map_mono (Measure.prod_mono (T₁.cond_map_le x) (T₂.cond_map_le x)) hJoin
    _ = _ := by
      rw [Measure.prod_smul_left, Measure.prod_smul_right, ← mul_smul,
        Measure.map_smul _ hJoin.aemeasurable, hRef]

/-- Two changes of disjoint coordinate sets, each not reading the other's set, applied with
independent fresh randomness. -/
noncomputable def prod (T₁ : LocalChange ν S₁ C₁) (T₂ : LocalChange ν S₂ C₂)
    (hdisj : Disjoint S₁ S₂) (h₁ : T₁.ReadsOutside S₂) (h₂ : T₂.ReadsOutside S₁) :
    LocalChange ν (S₁ ∪ S₂) (C₁ * C₂) where
  toFun q := by
    classical
    exact fun i => if i ∈ S₁ then T₁.toFun (q.1, freshEven q.2) i
      else T₂.toFun (q.1, freshOdd q.2) i
  measurable_toFun := by
    have hu : Measurable (fun q : (ι → ℝ≥0) × Fresh => (freshEven q.2, freshOdd q.2)) :=
      measurePreserving_freshEven_freshOdd.measurable.comp measurable_snd
    refine Measurable.of_eval fun i => ?_
    by_cases hi : i ∈ S₁
    · simpa only [ite_eq_left hi, Function.comp_apply] using
        (T₁.measurable_toFun.comp (measurable_fst.prodMk hu.fst)).eval (a := i)
    · simpa only [ite_eq_right hi, Function.comp_apply] using
        (T₂.measurable_toFun.comp (measurable_fst.prodMk hu.snd)).eval (a := i)
  apply_of_notMem q i hi := by
    have hS₁ : i ∉ S₁ := fun h => hi (Or.inl h)
    have hS₂ : i ∉ S₂ := fun h => hi (Or.inr h)
    simpa only [ite_eq_right hS₁] using T₂.apply_of_notMem (q.1, freshOdd q.2) i hS₂
  cond_map_le := by
    exact found_prod_cond_map_le T₁ T₂ hdisj h₁ h₂

end LocalChange
end FPPCurvature
