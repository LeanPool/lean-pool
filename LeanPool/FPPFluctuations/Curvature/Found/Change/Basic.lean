/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Fresh
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Outside

/-! Integrating conditional density bounds, enlarging the support of a change, and transporting
measures and nonnegative integrals through a change (pl:3854, pl:4936–4940, pl:5117–5122). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature
namespace LocalChange

variable {ι : Type*} {ν : ι → Measure ℝ≥0}

theorem ReadsOutside.anti [_hν : ∀ i, IsProbabilityMeasure (ν i)] {S : Set ι} {C : ℝ≥0∞}
    {T : LocalChange ν S C} {S' S'' : Set ι} (h : T.ReadsOutside S')
    (hS : S'' ⊆ S') : T.ReadsOutside S'' :=
  fun q q' hu hx i hi => h q q' hu (fun j hj => hx j (fun hj' => hj (hS hj'))) i hi

variable [hν : ∀ i, IsProbabilityMeasure (ν i)]
variable {S : Set ι} {C : ℝ≥0∞}

/-- No change. -/
noncomputable def id (S : Set ι) : LocalChange ν S 1 where
  toFun q := q.1
  measurable_toFun := measurable_fst
  apply_of_notMem _ _ _ := rfl
  cond_map_le x := by
    have h : Measurable (refill S x) :=
      (measurable_refill S).comp measurable_prodMk_left
    change ((Measure.infinitePi ν).prod freshLaw).map ((refill S x) ∘ Prod.fst) ≤ _
    rw [← Measure.map_map h measurable_fst, ← Measure.fst, Measure.fst_prod, one_smul]

omit hν in
private theorem found_apply_cond_le (T : LocalChange ν S C) (x : ι → ℝ≥0)
    {A : Set (ι → ℝ≥0)} (hA : MeasurableSet A) :
    (Measure.infinitePi ν).prod freshLaw {q | T.toFun (refill S x q.1, q.2) ∈ A} ≤
      C * condOutside ν S A x := by
  have hr : Measurable (refill S x) :=
    (measurable_refill S).comp measurable_prodMk_left
  have ht : Measurable (fun q : (ι → ℝ≥0) × Fresh => T.toFun (refill S x q.1, q.2)) :=
    T.measurable_toFun.comp ((hr.comp measurable_fst).prodMk measurable_snd)
  have h := T.cond_map_le x A
  rwa [Measure.map_apply ht hA, smul_apply, Measure.map_apply hr hA] at h

omit hν in
private theorem found_measurable_apply_refill (T : LocalChange ν S C) :
    Measurable (fun q : (ι → ℝ≥0) × ((ι → ℝ≥0) × Fresh) =>
      T.toFun (refill S q.1 q.2.1, q.2.2)) :=
  T.measurable_toFun.comp (((measurable_refill S).comp
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd))

private theorem found_integrate_cond_le (T : LocalChange ν S C) (η : Measure (ι → ℝ≥0))
    {A : Set (ι → ℝ≥0)} (hA : MeasurableSet A) :
    (η.prod ((Measure.infinitePi ν).prod freshLaw))
        {q | T.toFun (refill S q.1 q.2.1, q.2.2) ∈ A} ≤
      C * ∫⁻ x, condOutside ν S A x ∂η := by
  have hm : MeasurableSet {q : (ι → ℝ≥0) × ((ι → ℝ≥0) × Fresh) |
      T.toFun (refill S q.1 q.2.1, q.2.2) ∈ A} := found_measurable_apply_refill T hA
  rw [Measure.prod_apply hm, ← lintegral_const_mul C (measurable_condOutside ν S hA)]
  exact lintegral_mono fun x => found_apply_cond_le T x hA

/-- A change of `S` is a change of every larger set. -/
noncomputable def mono (T : LocalChange ν S C) {S' : Set ι} (hSS' : S ⊆ S') :
    LocalChange ν S' C where
  toFun := T.toFun
  measurable_toFun := T.measurable_toFun
  apply_of_notMem q i hi := T.apply_of_notMem q i (fun h => hi (hSS' h))
  cond_map_le x := by
    let P := Measure.infinitePi ν
    have hr : Measurable (refill S' x) :=
      (measurable_refill S').comp measurable_prodMk_left
    have ht : Measurable (fun q : (ι → ℝ≥0) × Fresh => T.toFun (refill S' x q.1, q.2)) :=
      T.measurable_toFun.comp ((hr.comp measurable_fst).prodMk measurable_snd)
    refine Measure.le_iff.2 fun A hA => ?_
    rw [Measure.map_apply ht hA, smul_apply, smul_eq_mul, Measure.map_apply hr hA]
    have h := found_integrate_cond_le T (P.map (refill S' x)) hA
    rw [lintegral_map (measurable_condOutside ν S hA) hr, condOutside_tower ν hSS' hA x] at h
    let f (q : ((ι → ℝ≥0) × (ι → ℝ≥0)) × Fresh) :=
      (refill S' x (refill S q.1.1 q.1.2), q.2)
    have hf : MeasurePreserving f ((P.prod P).prod freshLaw) ((P.map (refill S' x)).prod freshLaw)
      :=
      (show MeasurePreserving (refill S' x) P (P.map (refill S' x)) from ⟨hr, rfl⟩).prod
        (MeasurePreserving.id freshLaw) |>.comp
          ((measurePreserving_refill ν S).prod (MeasurePreserving.id freshLaw))
    have hReorder : MeasurePreserving
        (fun q : ((ι → ℝ≥0) × (ι → ℝ≥0)) × Fresh =>
          (refill S' x q.1.1, (q.1.2, q.2)))
        ((P.prod P).prod freshLaw) ((P.map (refill S' x)).prod (P.prod freshLaw)) :=
      (measurePreserving_prodAssoc _ _ _).comp
        (((show MeasurePreserving (refill S' x) P _ from ⟨hr, rfl⟩).prod
          (MeasurePreserving.id P)).prod (MeasurePreserving.id freshLaw))
    have hpre :
        (fun q : ((ι → ℝ≥0) × (ι → ℝ≥0)) × Fresh =>
          (refill S' x q.1.1, (q.1.2, q.2))) ⁻¹'
          {q | T.toFun (refill S q.1 q.2.1, q.2.2) ∈ A} =
          f ⁻¹' (T.toFun ⁻¹' A) := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, f, refill_refill_of_subset hSS']
    have hMeas : MeasurableSet {q : (ι → ℝ≥0) × ((ι → ℝ≥0) × Fresh) |
        T.toFun (refill S q.1 q.2.1, q.2.2) ∈ A} := found_measurable_apply_refill T hA
    have hChange := hReorder.measure_preimage hMeas.nullMeasurableSet
    rw [hpre] at hChange
    rw [← hChange] at h
    have hMap : ((P.map (refill S' x)).prod freshLaw) (T.toFun ⁻¹' A) =
        (P.prod freshLaw) {q | T.toFun (refill S' x q.1, q.2) ∈ A} := by
      exact ((show MeasurePreserving (refill S' x) P _ from ⟨hr, rfl⟩).prod
        (MeasurePreserving.id freshLaw)).measure_preimage
          (T.measurable_toFun hA).nullMeasurableSet |>.symm
    calc
      _ = ((P.map (refill S' x)).prod freshLaw) (T.toFun ⁻¹' A) := hMap.symm
      _ = ((P.prod P).prod freshLaw) (f ⁻¹' (T.toFun ⁻¹' A)) :=
        (hf.measure_preimage (T.measurable_toFun hA).nullMeasurableSet).symm
      _ ≤ _ := h

theorem map_le (T : LocalChange ν S C) :
    ((Measure.infinitePi ν).prod freshLaw).map T.toFun ≤ C • Measure.infinitePi ν := by
  let P := Measure.infinitePi ν
  refine Measure.le_iff.2 fun A hA => ?_
  have h : MeasurePreserving
      (fun q : (ι → ℝ≥0) × ((ι → ℝ≥0) × Fresh) => (refill S q.1 q.2.1, q.2.2))
      (P.prod (P.prod freshLaw)) (P.prod freshLaw) :=
    ((measurePreserving_refill ν S).prod (MeasurePreserving.id freshLaw)).comp
      ((measurePreserving_prodAssoc P P freshLaw).symm MeasurableEquiv.prodAssoc)
  rw [Measure.map_apply T.measurable_toFun hA, smul_apply, smul_eq_mul,
    ← h.measure_preimage (T.measurable_toFun hA).nullMeasurableSet]
  rw [← lintegral_condOutside ν S hA]
  exact found_integrate_cond_le T P hA

theorem lintegral_comp_le (T : LocalChange ν S C) {f : (ι → ℝ≥0) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f (T.toFun q) ∂(Measure.infinitePi ν).prod freshLaw ≤
      C * ∫⁻ x, f x ∂Measure.infinitePi ν := by
  rw [← lintegral_map hf T.measurable_toFun]
  change _ ≤ C • ∫⁻ x, f x ∂Measure.infinitePi ν
  rw [← lintegral_smul_measure]
  exact lintegral_mono' T.map_le le_rfl

theorem ae_comp (T : LocalChange ν S C) (_hC : C ≠ ⊤) {p : (ι → ℝ≥0) → Prop}
    (h : ∀ᵐ x ∂Measure.infinitePi ν, p x) :
    ∀ᵐ q ∂(Measure.infinitePi ν).prod freshLaw, p (T.toFun q) :=
  ae_of_ae_map T.measurable_toFun.aemeasurable (Measure.absolutelyContinuous_of_le_smul T.map_le h)

theorem measure_preimage_le (T : LocalChange ν S C) {B : Set (ι → ℝ≥0)} (hB : MeasurableSet B) :
    ((Measure.infinitePi ν).prod freshLaw) (T.toFun ⁻¹' B) ≤ C * Measure.infinitePi ν B := by
  have h := T.map_le B
  rwa [Measure.map_apply T.measurable_toFun hB, smul_apply] at h

end LocalChange
end FPPCurvature
