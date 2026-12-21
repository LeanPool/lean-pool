/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment
import LeanPool.KPZDirectedLandscape.Brownian.Bridge.Halves
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Symmetry
import LeanPool.KPZDirectedLandscape.Brownian.Stop.CappedHit
import LeanPool.KPZDirectedLandscape.Brownian.Stop.StrongMarkov
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.Compact

/-! Terminal reflection and the distribution of a closed upper hit for diffusion two. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace KPZDirectedLandscape.Brownian

/-! ## Symmetry of the terminal increment on the closed upper-hit event. -/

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
  rw [he, brownianNaturalFiltration, PathLaws.brownianNaturalFiltration,
    Filtration.natural_eq_comap]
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

/-- The closed upper hit of the relative path within a compact forward window. -/
@[expose] def upperHit (s : ℝ) (T : ℝ≥0) (u : ℝ) : Set C(ℝ, ℝ) :=
  {f | ∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ f (s + t) - f s}

private def reflectHalf (k : ℝ) (f : C(ℝ, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t => k * f t, continuous_const.mul (f.continuous.comp continuous_subtype_val)⟩

private theorem measurable_reflectHalf (k : ℝ) : Measurable (reflectHalf k) :=
  ContinuousMap.measurable_iff_eval.2 fun t =>
    measurable_const.mul (ContinuousMap.measurable_eval (t : ℝ))

private theorem reflectHalf_relative (k s : ℝ) (t : ℝ≥0) (f : C(ℝ, ℝ)) :
    reflectHalf k (reanchor s f) t - reflectHalf k (reanchor s f) 0 =
      k * (f (s + t) - f s) := by
  change k * (f (s + (t : ℝ)) - f s) - k * (f (s + ((0 : ℝ≥0) : ℝ)) - f s) = _
  rw [NNReal.coe_zero, add_zero, sub_self, mul_zero, sub_zero]

private theorem upperHit_eq_preimage_oneSided (s : ℝ) (T : ℝ≥0) (u : ℝ)
    {c : ℝ} (hc : 0 < c) :
    upperHit s T u = (reflectHalf c⁻¹ ∘ reanchor s) ⁻¹' oneSidedUpperHit T (u / c) := by
  ext f
  change (∃ t ∈ Icc (0 : ℝ) (T : ℝ), u ≤ f (s + t) - f s) ↔
    ∃ t : ℝ≥0, t ≤ T ∧ u / c ≤
      reflectHalf c⁻¹ (reanchor s f) t - reflectHalf c⁻¹ (reanchor s f) 0
  simp only [reflectHalf_relative, ← div_eq_inv_mul, div_le_div_iff_of_pos_right hc]
  exact ⟨fun ⟨t, ht, hu⟩ => ⟨⟨t, ht.1⟩, ht.2, hu⟩,
    fun ⟨t, ht, hu⟩ => ⟨t, ⟨t.coe_nonneg, NNReal.coe_le_coe.mpr ht⟩, hu⟩⟩

theorem measurableSet_upperHit (s : ℝ) (T : ℝ≥0) (u : ℝ) :
    MeasurableSet (upperHit s T u) := by
  rw [upperHit_eq_preimage_oneSided s T u (show (0 : ℝ) < 1 from zero_lt_one)]
  exact (measurableSet_oneSidedUpperHit _ _).preimage
    ((measurable_reflectHalf _).comp (measurable_reanchor s))

private theorem isBrownianReal_reflectHalf_map {W : PathLaw} (hW : is_two_sided_wiener₂ W) :
    IsBrownianReal (fun t (f : C(ℝ≥0, ℝ)) => f t)
      ((W.map (reflectHalf (Real.sqrt 2)⁻¹) : ProbabilityMeasure C(ℝ≥0, ℝ)) : Measure C(ℝ≥0,
        ℝ)) := by
  have hpos := ((is_two_sided_brownian_iff_standardized_halves 2 (by norm_num) 0 W).1 hW).1
  let k := (Real.sqrt 2)⁻¹
  refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall fun f => f.continuous⟩
  let eval : C(ℝ≥0, ℝ) → (I → ℝ) := fun f t => f t
  have he : Measurable eval := Measurable.of_eval fun t => ContinuousMap.measurable_eval (t : ℝ≥0)
  refine ⟨he.aemeasurable, ?_⟩
  change ((W : Measure C(ℝ, ℝ)).map (reflectHalf k)).map eval = _
  rw [Measure.map_map he (measurable_reflectHalf k)]
  have heval : (eval ∘ reflectHalf k) =
      fun f => I.restrict (fun t => standardizedHalf 2 0 (fun x => (x : ℝ)) t f) := by
    funext f t
    change k * f t = (Real.sqrt ((2 : ℝ≥0) : ℝ))⁻¹ * (f t - 0 * (t : ℝ))
    rw [zero_mul, sub_zero, NNReal.coe_ofNat]
  rw [heval]
  exact (hpos.toIsPreBrownianReal.hasLaw I).map_eq

theorem measure_upperHit_terminal_eq_reflect {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {T : ℝ≥0} (_hT : 0 < T) {u : ℝ} (hu : 0 < u)
    {A : Set ℝ} (hA : MeasurableSet A) (hle : A ⊆ Iio u) :
    (W : Measure C(ℝ, ℝ))
        (upperHit s T u ∩ {f | f (s + T) - f s ∈ A}) =
      (W : Measure C(ℝ, ℝ)) {f | 2 * u - (f (s + T) - f s) ∈ A} := by
  let c := Real.sqrt 2
  have hc : 0 < c := Real.sqrt_pos.2 (by norm_num)
  let F := reflectHalf c⁻¹ ∘ reanchor s
  let B := (fun x : ℝ => c * x) ⁻¹' A
  let V := W.map (reflectHalf c⁻¹)
  have hB : MeasurableSet B := hA.preimage (measurable_const.mul measurable_id)
  have hF : Measurable F := (measurable_reflectHalf _).comp (measurable_reanchor s)
  have hmap : (W : Measure C(ℝ, ℝ)).map F = (V : Measure C(ℝ≥0, ℝ)) := by
    rw [← Measure.map_map (measurable_reflectHalf _) (measurable_reanchor s), map_reanchor hW s]
    rfl
  have hvalue (f : C(ℝ, ℝ)) : c * (F f T - F f 0) = f (s + T) - f s := by
    change c * (reflectHalf c⁻¹ (reanchor s f) T - reflectHalf c⁻¹ (reanchor s f) 0) = _
    rw [reflectHalf_relative, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  let L : Set C(ℝ≥0, ℝ) := oneSidedUpperHit T (u / c) ∩ {g | g T - g 0 ∈ B}
  let R : Set C(ℝ≥0, ℝ) := {g | 2 * (u / c) - (g T - g 0) ∈ B}
  have hm : Measurable (fun g : C(ℝ≥0, ℝ) => g T - g 0) :=
    (ContinuousMap.measurable_eval T).sub (ContinuousMap.measurable_eval 0)
  have hL : MeasurableSet L := (measurableSet_oneSidedUpperHit _ _).inter (hB.preimage hm)
  have hR : MeasurableSet R := hB.preimage (measurable_const.sub hm)
  have hrhit : R ⊆ oneSidedUpperHit T (u / c) := by
    intro g hg
    have hg' : c * (2 * (u / c) - (g T - g 0)) < u := hle hg
    have hd : c * (u / c) = u := by field_simp
    refine ⟨T, le_rfl, (le_of_lt ((mul_lt_mul_iff_right₀ hc).mp ?_))⟩
    rw [hd]
    linarith only [hg', hd]
  have hsym : (V : Measure C(ℝ≥0, ℝ)) L = (V : Measure C(ℝ≥0, ℝ)) R := by
    have hs := oneSidedUpperHit_terminal_symmetry (isBrownianReal_reflectHalf_map hW)
      T (div_pos hu hc) hB
    change (V : Measure C(ℝ≥0, ℝ)) L =
      (V : Measure C(ℝ≥0, ℝ)) (oneSidedUpperHit T (u / c) ∩ R) at hs
    rwa [inter_eq_right.mpr hrhit] at hs
  have hleft : F ⁻¹' L = upperHit s T u ∩ {f | f (s + T) - f s ∈ A} := by
    rw [upperHit_eq_preimage_oneSided s T u hc]
    ext f
    change (F f ∈ oneSidedUpperHit T (u / c) ∧ c * (F f T - F f 0) ∈ A) ↔
      (F f ∈ oneSidedUpperHit T (u / c) ∧ f (s + T) - f s ∈ A)
    rw [hvalue]
  have hright : F ⁻¹' R = {f | 2 * u - (f (s + T) - f s) ∈ A} := by
    ext f
    change c * (2 * (u / c) - (F f T - F f 0)) ∈ A ↔
      2 * u - (f (s + T) - f s) ∈ A
    have hd : c * (u / c) = u := by field_simp
    rw [mul_sub, mul_comm 2, ← mul_assoc, hd, mul_comm u, hvalue]
  rw [← hmap, Measure.map_apply hF hL, Measure.map_apply hF hR, hleft, hright] at hsym
  exact hsym

theorem measure_upperHit_eq_two_mul {W : PathLaw} (hW : is_two_sided_wiener₂ W)
    (s : ℝ) {T : ℝ≥0} (hT : 0 < T) {u : ℝ} (hu : 0 < u) :
    (W : Measure C(ℝ, ℝ)) (upperHit s T u) =
      2 * (W : Measure C(ℝ, ℝ)) {f | u ≤ f (s + T) - f s} := by
  let μ : Measure C(ℝ, ℝ) := W
  let X : C(ℝ, ℝ) → ℝ := fun f => f (s + T) - f s
  let low := upperHit s T u ∩ X ⁻¹' Iio u
  let high := X ⁻¹' Ici u
  let above := X ⁻¹' Ioi u
  let atLevel := X ⁻¹' {u}
  have hm : Measurable X :=
    (ContinuousMap.measurable_eval (s + T)).sub (ContinuousMap.measurable_eval s)
  have hhigh : high ⊆ upperHit s T u := fun f hf =>
    ⟨T, ⟨T.coe_nonneg, le_rfl⟩, hf⟩
  have hsplit : low ∪ high = upperHit s T u := by
    ext f
    exact ⟨fun h => h.elim And.left (fun hh => hhigh hh), fun hf =>
      (lt_or_ge (X f) u).elim (fun hl => Or.inl ⟨hf, hl⟩) Or.inr⟩
  have hdisj : Disjoint low high :=
    disjoint_left.2 fun _ hl hh => (not_lt_of_ge hh) hl.2
  have hlow : μ low = μ above := by
    have hr := measure_upperHit_terminal_eq_reflect hW s hT hu measurableSet_Iio
      (Subset.rfl : Iio u ⊆ Iio u)
    have he : {f : C(ℝ, ℝ) | 2 * u - (f (s + T) - f s) ∈ Iio u} = above := by
      ext f
      change 2 * u - X f < u ↔ u < X f
      constructor <;> intro h <;> linarith only [h]
    rwa [he] at hr
  have hv : (2 : ℝ≥0) * T ≠ 0 := mul_ne_zero (by norm_num) hT.ne'
  have hatom : μ atLevel = 0 := by
    have hl := (hasLaw_increment hW s (s + T)).map_eq
    have htime : s + (T : ℝ) - s = T := add_sub_cancel_left s (T : ℝ)
    rw [htime, zero_mul, abs_of_nonneg T.coe_nonneg, Real.toNNReal_coe] at hl
    have := nullSingletonClass_gaussianReal (μ := 0) hv
    rw [← Measure.map_apply hm (measurableSet_singleton u), hl, measure_singleton]
  have hhigh_eq : high = above ∪ atLevel := by
    ext f
    change u ≤ X f ↔ u < X f ∨ X f = u
    rw [le_iff_lt_or_eq, eq_comm]
  have hdisj' : Disjoint above atLevel := disjoint_left.2 fun f hf he => by
    change u < X f at hf
    change X f = u at he
    exact hf.ne he.symm
  have heq : μ high = μ above := by
    rw [hhigh_eq, measure_union hdisj' ((measurableSet_singleton u).preimage hm), hatom, add_zero]
  change μ (upperHit s T u) = 2 * μ high
  rw [← hsplit, measure_union hdisj (measurableSet_Ici.preimage hm), hlow, ← heq, two_mul]

end KPZDirectedLandscape.Brownian
