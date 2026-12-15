/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Change.Fresh

/-! Composition and uniform mixtures of local changes (pl:3854, pl:4922). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature
namespace LocalChange

variable {ι : Type*} {ν : ι → Measure ℝ≥0} [∀ i, IsProbabilityMeasure (ν i)]
variable {S : Set ι} {C C₁ C₂ : ℝ≥0∞}

omit [∀ i, IsProbabilityMeasure (ν i)] in
private theorem found_measurable_conditional_change (T : LocalChange ν S C) (x : ι → ℝ≥0) :
    Measurable (fun q : (ι → ℝ≥0) × Fresh => T.toFun (refill S x q.1, q.2)) :=
  T.measurable_toFun.comp (((measurable_refill S).comp
    (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)

private theorem found_comp_cond_map_le (T₂ : LocalChange ν S C₂) (T₁ : LocalChange ν S C₁)
    (x : ι → ℝ≥0) :
    ((Measure.infinitePi ν).prod freshLaw).map
        (fun q => T₂.toFun (T₁.toFun (refill S x q.1, freshEven q.2), freshOdd q.2)) ≤
      (C₁ * C₂) • (Measure.infinitePi ν).map (refill S x) := by
  let P := Measure.infinitePi ν
  let f₁ (q : (ι → ℝ≥0) × Fresh) := T₁.toFun (refill S x q.1, q.2)
  have hf₁ : Measurable f₁ := found_measurable_conditional_change T₁ x
  have hr : Measurable (refill S x) :=
    (measurable_refill S).comp measurable_prodMk_left
  have hSplit : MeasurePreserving
      (fun q : (ι → ℝ≥0) × Fresh => ((q.1, freshEven q.2), freshOdd q.2))
      (P.prod freshLaw) ((P.prod freshLaw).prod freshLaw) :=
    ((measurePreserving_prodAssoc P freshLaw freshLaw).symm MeasurableEquiv.prodAssoc).comp
      ((MeasurePreserving.id P).prod measurePreserving_freshEven_freshOdd)
  have hlaw : (P.prod freshLaw).map
      (fun q => T₂.toFun (T₁.toFun (refill S x q.1, freshEven q.2), freshOdd q.2)) =
        (((P.prod freshLaw).map f₁).prod freshLaw).map T₂.toFun := by
    calc
      _ = ((P.prod freshLaw).prod freshLaw).map (T₂.toFun ∘ Prod.map f₁ _root_.id) := by
        rw [← hSplit.map_eq, Measure.map_map
          (T₂.measurable_toFun.comp (hf₁.prodMap measurable_id)) hSplit.measurable]
        rfl
      _ = _ := by
        rw [← Measure.map_map T₂.measurable_toFun (hf₁.prodMap measurable_id),
          ← Measure.map_prod_map _ _ hf₁ measurable_id, Measure.map_id]
  have hcond : (((P.map (refill S x)).prod freshLaw).map T₂.toFun) =
      (P.prod freshLaw).map (fun q => T₂.toFun (refill S x q.1, q.2)) := by
    calc
      _ = ((P.prod freshLaw).map (Prod.map (refill S x) _root_.id)).map T₂.toFun := by
        rw [← Measure.map_prod_map _ _ hr measurable_id, Measure.map_id]
      _ = _ := Measure.map_map T₂.measurable_toFun (hr.prodMap measurable_id)
  rw [hlaw]
  calc
    _ ≤ (((C₁ • P.map (refill S x)).prod freshLaw).map T₂.toFun) :=
      Measure.map_mono (Measure.prod_mono (T₁.cond_map_le x) le_rfl) T₂.measurable_toFun
    _ = C₁ • ((P.prod freshLaw).map (fun q => T₂.toFun (refill S x q.1, q.2))) := by
      rw [Measure.prod_smul_left, Measure.map_smul _ T₂.measurable_toFun.aemeasurable, hcond]
    _ ≤ _ := by
      rw [mul_smul]
      gcongr
      exact T₂.cond_map_le x

/-- `T₂` after `T₁`, with independent fresh randomness. -/
noncomputable def comp (T₂ : LocalChange ν S C₂) (T₁ : LocalChange ν S C₁) :
    LocalChange ν S (C₁ * C₂) where
  toFun q := T₂.toFun (T₁.toFun (q.1, freshEven q.2), freshOdd q.2)
  measurable_toFun := by
    have hu : Measurable (fun q : (ι → ℝ≥0) × Fresh => (freshEven q.2, freshOdd q.2)) :=
      measurePreserving_freshEven_freshOdd.measurable.comp measurable_snd
    exact T₂.measurable_toFun.comp
      ((T₁.measurable_toFun.comp (measurable_fst.prodMk hu.fst)).prodMk hu.snd)
  apply_of_notMem q i hi := by
    rw [T₂.apply_of_notMem _ i hi]
    exact T₁.apply_of_notMem _ i hi
  cond_map_le := by
    exact found_comp_cond_map_le T₂ T₁

omit [∀ i, IsProbabilityMeasure (ν i)] in
private theorem found_measurable_select {k : ℕ} (T : Fin k → LocalChange ν S C) :
    Measurable (fun q : Fin k × ((ι → ℝ≥0) × Fresh) => (T q.1).toFun q.2) := by
  intro A hA
  have hpre :
      (fun q : Fin k × ((ι → ℝ≥0) × Fresh) => (T q.1).toFun q.2) ⁻¹' A =
        ⋃ j, ({j} : Set (Fin k)) ×ˢ ((T j).toFun ⁻¹' A) := by
    ext q
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h => ⟨q.1, rfl, h⟩, fun ⟨j, hj, h⟩ => hj.symm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun j =>
    (measurableSet_singleton j).prod ((T j).measurable_toFun hA)

private theorem found_mix_cond_map_le {k : ℕ} [NeZero k] (T : Fin k → LocalChange ν S C)
    (x : ι → ℝ≥0) :
    ((Measure.infinitePi ν).prod freshLaw).map
        (fun q => (T (freshIndex k (q.2 0))).toFun (refill S x q.1, freshTail q.2)) ≤
      C • (Measure.infinitePi ν).map (refill S x) := by
  let P := Measure.infinitePi ν
  let U := uniformOn (Set.univ : Set (Fin k))
  let f (q : Fin k × ((ι → ℝ≥0) × Fresh)) := (T q.1).toFun (refill S x q.2.1, q.2.2)
  have hr : Measurable (refill S x) :=
    (measurable_refill S).comp measurable_prodMk_left
  have hf : Measurable f :=
    (found_measurable_select T).comp
      (measurable_id.prodMap (hr.prodMap measurable_id))
  have hInput : MeasurePreserving
      (fun q : (ι → ℝ≥0) × Fresh => (freshIndex k (q.2 0), (q.1, freshTail q.2)))
      (P.prod freshLaw) (U.prod (P.prod freshLaw)) :=
    ((measurePreserving_prodAssoc U P freshLaw).comp
      ((Measure.measurePreserving_swap (μ := P) (ν := U)).prod (MeasurePreserving.id
        freshLaw))).comp
        (((measurePreserving_prodAssoc P U freshLaw).symm MeasurableEquiv.prodAssoc).comp
          ((MeasurePreserving.id P).prod (measurePreserving_freshIndex_freshTail k)))
  have heq : (P.prod freshLaw).map
      (fun q => (T (freshIndex k (q.2 0))).toFun (refill S x q.1, freshTail q.2)) =
      (U.prod (P.prod freshLaw)).map f :=
    hInput.map_eq ▸ (Measure.map_map hf hInput.measurable).symm
  rw [heq]
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply hf hA, Measure.prod_apply (hf hA)]
  calc
    _ ≤ ∫⁻ _ : Fin k, (C • P.map (refill S x)) A ∂U := by
      apply lintegral_mono
      intro j
      have h := (T j).cond_map_le x A
      rwa [Measure.map_apply (found_measurable_conditional_change (T j) x) hA] at h
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]

/-- A uniform mixture of `k` changes of the same set, chosen by the first fresh variable. -/
noncomputable def mix {k : ℕ} [NeZero k] (T : Fin k → LocalChange ν S C) :
    LocalChange ν S C where
  toFun q := (T (freshIndex k (q.2 0))).toFun (q.1, freshTail q.2)
  measurable_toFun := by
    have hu : Measurable (fun q : (ι → ℝ≥0) × Fresh => (freshIndex k (q.2 0), freshTail q.2)) :=
      (measurePreserving_freshIndex_freshTail k).measurable.comp measurable_snd
    exact (found_measurable_select T).comp (hu.fst.prodMk (measurable_fst.prodMk hu.snd))
  apply_of_notMem q i hi := (T (freshIndex k (q.2 0))).apply_of_notMem _ i hi
  cond_map_le := by
    exact found_mix_cond_map_le T

end LocalChange
end FPPCurvature
