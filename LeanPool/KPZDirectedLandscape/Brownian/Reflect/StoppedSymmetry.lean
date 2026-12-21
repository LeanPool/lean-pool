/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import LeanPool.KPZDirectedLandscape.Brownian.Stop.CappedHit
import LeanPool.KPZDirectedLandscape.Brownian.Stop.StrongMarkov
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.Compact

/-! Symmetry of the terminal increment on the closed upper-hit event. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

private def oneSidedUpperHit (T : ℝ≥0) (u : ℝ) : Set C(ℝ≥0, ℝ) :=
  {f | ∃ t ≤ T, u ≤ f t - f 0}

private theorem oneSidedUpperHit_measurable_natural (T : ℝ≥0) (u : ℝ) :
    MeasurableSet[brownianNaturalFiltration T] (oneSidedUpperHit T u) := by
  obtain ⟨D, hcount, hD, hdense⟩ := TopologicalSpace.exists_countable_dense_subset (Iic T)
  have hzero : (0 : ℝ≥0) ∈ Iic T := mem_Iic.2 (show (0 : ℝ≥0) ≤ T from bot_le)
  let past : C(ℝ≥0, ℝ) → (Iic T → ℝ) := fun f t => f t
  let tests : Set (Iic T → ℝ) :=
    ⋂ n : ℕ, ⋃ t : D, {g | u - 1 / (n + 1 : ℝ) < g ⟨t, hD t.property⟩ - g ⟨0, hzero⟩}
  have htests : MeasurableSet tests := by
    have : Countable D := hcount.to_subtype
    exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun t =>
      measurableSet_lt measurable_const
        ((measurable_pi_apply (X := fun _ : Iic T => ℝ) ⟨t, hD t.property⟩).sub
          (measurable_pi_apply (X := fun _ : Iic T => ℝ) ⟨0, hzero⟩))
  have he : oneSidedUpperHit T u = past ⁻¹' tests := by
    ext f
    simp only [oneSidedUpperHit, mem_ofPred_eq, mem_preimage, tests, mem_iInter, mem_iUnion]
    let g : ℝ≥0 → ℝ := fun t => f t - f 0
    have hg : Continuous g := f.continuous.sub continuous_const
    constructor
    · rintro ⟨t, ht, hu⟩ n
      have hε : 0 < 1 / (n + 1 : ℝ) := by positivity
      have hopen : IsOpen (g ⁻¹' Ioi (u - 1 / (n + 1 : ℝ))) := isOpen_Ioi.preimage hg
      obtain ⟨d, hd, hdD⟩ := mem_closure_iff.1 (hdense ht) _ hopen
        (show t ∈ g ⁻¹' Ioi (u - 1 / (n + 1 : ℝ)) from
          (sub_lt_self _ hε).trans_le hu)
      exact ⟨⟨d, hdD⟩, hd⟩
    · intro h
      have hc : IsCompact (Iic T) := by
        simpa only [Icc_bot] using (isCompact_Icc (a := (⊥ : ℝ≥0)) (b := T))
      obtain ⟨t, ht, hmax⟩ := hc.exists_isMaxOn ⟨0, hzero⟩ hg.continuousOn
      refine ⟨t, ht, le_of_not_gt fun hlt => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      obtain ⟨d, hd⟩ := h n
      have htd : g d ≤ g t := hmax (hD d.property)
      change u - 1 / (n + 1 : ℝ) < g d at hd
      linarith only [hn, hd, htd]
  rw [he, brownianNaturalFiltration, Filtration.natural_eq_comap]
  exact ⟨tests, htests, rfl⟩

private theorem measurableSet_oneSidedUpperHit (T : ℝ≥0) (u : ℝ) :
    MeasurableSet (oneSidedUpperHit T u) :=
  brownianNaturalFiltration.le T _ (oneSidedUpperHit_measurable_natural T u)

private theorem oneSidedUpperHit_measurable_stopped (T : ℝ≥0) (u : ℝ) :
    MeasurableSet[(cappedUpperHit_isStoppingTime T u).measurableSpace]
      (oneSidedUpperHit T u) := by
  let τ := cappedUpperHit T u
  have hτ := cappedUpperHit_isStoppingTime T u
  apply (hτ.measurableSet _).2
  refine ⟨le_iSup brownianNaturalFiltration T _ (oneSidedUpperHit_measurable_natural T u), ?_⟩
  intro t
  by_cases ht : T ≤ t
  · have hs : {f | (τ f : WithTop ℝ≥0) ≤ t} = univ :=
      eq_univ_of_forall fun f => WithTop.coe_le_coe.mpr ((cappedUpperHit_le T u f).trans ht)
    rw [hs, inter_univ]
    exact brownianNaturalFiltration.mono ht _ (oneSidedUpperHit_measurable_natural T u)
  · have hs : oneSidedUpperHit T u ∩ {f | (τ f : WithTop ℝ≥0) ≤ t} =
        {f | (τ f : WithTop ℝ≥0) ≤ t} := by
      refine inter_eq_right.mpr fun f hf => ?_
      by_contra hn
      have he : {x : ℝ≥0 | x ≤ T ∧ u ≤ f x - f 0} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun x hx => hn ⟨x, hx.1, hx.2⟩
      have hcap : τ f = T := by simp only [τ, cappedUpperHit, he, insert_empty_eq, csInf_singleton]
      exact ht (hcap ▸ WithTop.coe_le_coe.mp hf)
    rw [hs]
    exact hτ t

private theorem oneSided_map_neg {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ))) :
    (W : Measure C(ℝ≥0, ℝ)).map (fun f => -f) = (W : Measure C(ℝ≥0, ℝ)) := by
  have hm : Measurable (fun f : C(ℝ≥0, ℝ) => -f) :=
    ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).neg
  have h : W.map (fun f => -f) = W := by
    apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
    intro m a
    let x : Fin m → ℝ≥0 := fun i => a i
    let I : Finset ℝ≥0 := Finset.univ.image x
    let read : (I → ℝ) → (Fin m → ℝ) := fun g i => g ⟨x i, Finset.mem_image_of_mem x
      (Finset.mem_univ i)⟩
    have hr : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
    apply ProbabilityMeasure.toMeasure_injective
    rw [FieldProbability.toMeasure_fieldMarginal, FieldProbability.toMeasure_fieldMarginal,
      ProbabilityMeasure.toMeasure_map W,
      Measure.map_map (FieldProbability.measurable_fieldMarginal_eval x) hm]
    have hread : HasLaw read ((BrownianReal.projectiveFamily I).map read)
      (BrownianReal.projectiveFamily I) :=
      ⟨hr.aemeasurable, rfl⟩
    exact (hread.fun_comp (hW.neg.toIsPreBrownianReal.hasLaw I)).map_eq.trans
      ((hread.fun_comp (hW.toIsPreBrownianReal.hasLaw I)).map_eq.symm)
  exact (ProbabilityMeasure.toMeasure_map W).symm.trans
    (congrArg ProbabilityMeasure.toMeasure h)

private theorem map_restrict_cappedUpperHit_pair {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (u : ℝ) :
    let τ := cappedUpperHit T u
    let μ : Measure C(ℝ≥0, ℝ) := W
    let ν := μ.restrict (oneSidedUpperHit T u)
    ν.map (fun f => (τ f, postStopIncrementPath τ f)) = (ν.map τ).prod μ := by
  intro τ μ ν
  have hτ := cappedUpperHit_isStoppingTime T u
  have hstop : Measurable[hτ.measurableSpace] τ :=
    (WithTop.measurable_untopD 0).comp hτ.measurable
  have hm := hstop.mono hτ.measurableSpace_le le_rfl
  have hp := measurable_postStopIncrementPath hτ
  obtain ⟨hlaw, hind⟩ := hasLaw_indep_postStopIncrementPath hW hτ T (cappedUpperHit_le T u)
  symm
  apply Measure.prod_eq
  intro S B hS hB
  have hA := oneSidedUpperHit_measurable_stopped T u
  have hAS := (hS.preimage hstop).inter hA
  have hprod := ((Indep_iff _ _ _).mp hind) (τ ⁻¹' S ∩ oneSidedUpperHit T u)
    (postStopIncrementPath τ ⁻¹' B) hAS ⟨B, hB, rfl⟩
  have hpre : (fun f => (τ f, postStopIncrementPath τ f)) ⁻¹' (S ×ˢ B) ∩
      oneSidedUpperHit T u = (τ ⁻¹' S ∩ oneSidedUpperHit T u) ∩
        postStopIncrementPath τ ⁻¹' B := by
    ext f
    exact ⟨fun ⟨⟨hs, hb⟩, ha⟩ => ⟨⟨hs, ha⟩, hb⟩, fun ⟨⟨hs, ha⟩, hb⟩ => ⟨⟨hs, hb⟩, ha⟩⟩
  rw [Measure.map_apply (hm.prodMk hp) (hS.prod hB),
    Measure.map_apply hm hS]
  change (μ.restrict _ ) _ = (μ.restrict _) _ * μ B
  rw [Measure.restrict_apply ((hS.prod hB).preimage (hm.prodMk hp)), hpre,
    Measure.restrict_apply (hS.preimage hm), hprod, ← Measure.map_apply hp hB, hlaw.map_eq]

private theorem oneSidedUpperHit_terminal_symmetry {W : ProbabilityMeasure C(ℝ≥0, ℝ)}
    (hW : IsBrownianReal (fun t f => f t) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) {u : ℝ} (hu : 0 < u) {A : Set ℝ} (hA : MeasurableSet A) :
    (W : Measure C(ℝ≥0, ℝ)) (oneSidedUpperHit T u ∩ {f | f T - f 0 ∈ A}) =
      (W : Measure C(ℝ≥0, ℝ))
        (oneSidedUpperHit T u ∩ {f | 2 * u - (f T - f 0) ∈ A}) := by
  let τ := cappedUpperHit T u
  let μ : Measure C(ℝ≥0, ℝ) := W
  let ν := μ.restrict (oneSidedUpperHit T u)
  let pair := fun f => (τ f, postStopIncrementPath τ f)
  let E : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ := fun p => u + p.2 (T - p.1)
  let N : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0 × C(ℝ≥0, ℝ) := Prod.map id (fun f => -f)
  have hmτ : Measurable τ :=
    (WithTop.measurable_untopD 0).comp (cappedUpperHit_isStoppingTime T u).measurable'
  have hp := hmτ.prodMk (measurable_postStopIncrementPath (cappedUpperHit_isStoppingTime T u))
  have hE : Measurable E := by
    exact measurable_const.add (continuous_eval.measurable.comp
      (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
  have hneg : Measurable (fun f : C(ℝ≥0, ℝ) => -f) :=
    ContinuousMap.measurable_iff_eval.2 fun t => (ContinuousMap.measurable_eval t).neg
  have hN : Measurable N := measurable_id.prodMap hneg
  have hmap : ν.map pair = (ν.map τ).prod μ := map_restrict_cappedUpperHit_pair hW T u
  have hsym : (ν.map pair).map N = ν.map pair := by
    rw [hmap, ← Measure.map_prod_map _ _ measurable_id hneg, Measure.map_id, oneSided_map_neg hW]
  have hend (f : C(ℝ≥0, ℝ)) (hf : f ∈ oneSidedUpperHit T u) :
      E (pair f) = f T - f 0 ∧ E (N (pair f)) = 2 * u - (f T - f 0) := by
    have he := cappedUpperHit_attains T hu f hf
    have hadd : τ f + (T - τ f) = T := add_tsub_cancel_of_le (cappedUpperHit_le T u f)
    constructor
    · change u + (f (τ f + (T - τ f)) - f (τ f)) = f T - f 0
      rw [hadd]
      linarith only [he]
    · change u + -(f (τ f + (T - τ f)) - f (τ f)) = 2 * u - (f T - f 0)
      rw [hadd]
      linarith only [he]
  have hset : pair ⁻¹' (E ⁻¹' A) ∩ oneSidedUpperHit T u =
      oneSidedUpperHit T u ∩ {f | f T - f 0 ∈ A} := by
    ext f
    change (E (pair f) ∈ A ∧ f ∈ oneSidedUpperHit T u) ↔
      (f ∈ oneSidedUpperHit T u ∧ f T - f 0 ∈ A)
    exact ⟨fun ⟨he, hh⟩ => ⟨hh, (hend f hh).1 ▸ he⟩,
      fun ⟨hh, he⟩ => ⟨(hend f hh).1.symm ▸ he, hh⟩⟩
  have hsetN : pair ⁻¹' (N ⁻¹' (E ⁻¹' A)) ∩ oneSidedUpperHit T u =
      oneSidedUpperHit T u ∩ {f | 2 * u - (f T - f 0) ∈ A} := by
    ext f
    change (E (N (pair f)) ∈ A ∧ f ∈ oneSidedUpperHit T u) ↔
      (f ∈ oneSidedUpperHit T u ∧ 2 * u - (f T - f 0) ∈ A)
    exact ⟨fun ⟨he, hh⟩ => ⟨hh, (hend f hh).2 ▸ he⟩,
      fun ⟨hh, he⟩ => ⟨(hend f hh).2.symm ▸ he, hh⟩⟩
  have hl := congrArg (fun (ρ : Measure (ℝ≥0 × C(ℝ≥0, ℝ))) => ρ (E ⁻¹' A)) hsym
  rw [Measure.map_apply hN (hA.preimage hE), Measure.map_apply hp ((hA.preimage hE).preimage hN),
    Measure.map_apply hp (hA.preimage hE)] at hl
  change ν _ = ν _ at hl
  rw [Measure.restrict_apply (((hA.preimage hE).preimage hN).preimage hp),
    Measure.restrict_apply ((hA.preimage hE).preimage hp), hsetN, hset] at hl
  exact hl.symm

end KPZDirectedLandscape.Brownian
