/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Brownian.Fdd.Increment

import LeanPool.KPZDirectedLandscape.Brownian.Bridge.Halves
import LeanPool.KPZDirectedLandscape.Brownian.Wiener.ContinuousLaw
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.OrderClosed
import LeanPool.KPZDirectedLandscape.Brownian.Fdd.GridLaw
import LeanPool.KPZDirectedLandscape.FieldProbability.Evaluation.LawExt

/-! Existence and uniqueness of the two-sided Brownian law for every diffusion and drift. -/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace KPZDirectedLandscape.Brownian

/-! ## Gluing independent Brownian half-paths -/

private abbrev HalfPath := C(ℝ≥0, ℝ)

-- The first coordinate supplies the positive ray and the second the negative ray.
private noncomputable def gluedPath (d : ℝ≥0) (m : ℝ) (p : HalfPath × HalfPath) : C(ℝ, ℝ) := by
  classical
  refine ⟨fun x => Real.sqrt (d : ℝ) *
    (if x ≤ 0 then p.2 (Real.toNNReal (-x)) - p.2 0
     else p.1 (Real.toNNReal x) - p.1 0) + m * x, ?_⟩
  apply (continuous_const.mul ?_).add (continuous_const.mul continuous_id)
  refine continuous_if_le continuous_id continuous_const
    ((p.2.continuous.comp (continuous_real_toNNReal.comp continuous_neg)).sub
      continuous_const).continuousOn
    ((p.1.continuous.comp continuous_real_toNNReal).sub continuous_const).continuousOn ?_
  intro x hx
  change x = 0 at hx
  subst x
  simp

private theorem measurable_gluedPath (d : ℝ≥0) (m : ℝ) :
    Measurable (gluedPath d m) := by
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  change Measurable (fun p : HalfPath × HalfPath => Real.sqrt (d : ℝ) *
    (if x ≤ 0 then p.2 (Real.toNNReal (-x)) - p.2 0
     else p.1 (Real.toNNReal x) - p.1 0) + m * x)
  by_cases hx : x ≤ 0
  · simp only [ite_eq_left hx]
    exact (((ContinuousMap.measurable_eval _).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval _).comp measurable_snd)).const_mul _ |>.add_const _
  · simp only [ite_eq_right hx]
    exact (((ContinuousMap.measurable_eval _).comp measurable_fst).sub
      ((ContinuousMap.measurable_eval _).comp measurable_fst)).const_mul _ |>.add_const _

private theorem gluedPath_nonneg (d : ℝ≥0) (m : ℝ) (p : HalfPath × HalfPath) (t : ℝ≥0) :
    gluedPath d m p (t : ℝ) = Real.sqrt (d : ℝ) * (p.1 t - p.1 0) + m * (t : ℝ) := by
  change Real.sqrt (d : ℝ) *
    (if (t : ℝ) ≤ 0 then p.2 (Real.toNNReal (-(t : ℝ))) - p.2 0
     else p.1 (Real.toNNReal (t : ℝ)) - p.1 0) + m * (t : ℝ) = _
  rcases eq_or_lt_of_le t.coe_nonneg with ht | ht
  · have ht' : t = 0 := NNReal.eq ht.symm
    subst t
    simp
  · rw [ite_eq_right (not_le_of_gt ht), Real.toNNReal_coe]

private theorem gluedPath_nonpos (d : ℝ≥0) (m : ℝ) (p : HalfPath × HalfPath) (t : ℝ≥0) :
    gluedPath d m p (-(t : ℝ)) = Real.sqrt (d : ℝ) * (p.2 t - p.2 0) + m * -(t : ℝ) := by
  change Real.sqrt (d : ℝ) *
    (if -(t : ℝ) ≤ 0 then p.2 (Real.toNNReal (- -(t : ℝ))) - p.2 0
     else p.1 (Real.toNNReal (-(t : ℝ))) - p.1 0) + m * -(t : ℝ) = _
  rw [ite_eq_left (neg_nonpos.mpr t.coe_nonneg), neg_neg, Real.toNNReal_coe]

private theorem standardize_glued_value (d : ℝ≥0) (hd : 0 < d) (m x y : ℝ) :
    (Real.sqrt (d : ℝ))⁻¹ * (Real.sqrt (d : ℝ) * y + m * x - m * x) = y := by
  have hs : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hd)).ne'
  rw [add_sub_cancel_right, inv_mul_cancel_left₀ hs]

private theorem glued_readout_isBrownian {P : Measure (HalfPath × HalfPath)}
    {μ : Measure HalfPath} {G : HalfPath × HalfPath → C(ℝ, ℝ)}
    {read : ℝ≥0 → C(ℝ, ℝ) → ℝ} {proj : HalfPath × HalfPath → HalfPath}
    (hG : Measurable G) (hread : ∀ t, Measurable (read t))
    (hcont : ∀ f, Continuous (fun t => read t f))
    (hproj : MeasurePreserving proj P μ)
    (hW : IsPreBrownianReal (fun t f => f t) μ)
    (he : (fun p t => read t (G p)) =ᵐ[P] fun p t => proj p t) :
    IsBrownianReal read (P.map G) where
  hasLaw I := by
    let E (f : C(ℝ, ℝ)) (t : I) := read t f
    let H (f : HalfPath) (t : I) := f t
    have hE : Measurable E := .of_eval fun t => hread t
    have hH : Measurable H := .of_eval fun t => ContinuousMap.measurable_eval (t : ℝ≥0)
    refine ⟨hE.aemeasurable, ?_⟩
    change (P.map G).map E = _
    rw [Measure.map_map hE hG]
    have hEq : E ∘ G =ᵐ[P] H ∘ proj := he.mono fun p hp => funext fun t => congrFun hp t
    rw [Measure.map_congr hEq, ← Measure.map_map hH hproj.measurable, hproj.map_eq]
    exact (hW.hasLaw I).map_eq
  cont := Eventually.of_forall hcont

private theorem glued_indepFun_map {P : Measure (HalfPath × HalfPath)}
    {G : HalfPath × HalfPath → C(ℝ, ℝ)} {R L : C(ℝ, ℝ) → ℝ≥0 → ℝ}
    (hG : Measurable G) (hR : Measurable R) (hL : Measurable L) [IsFiniteMeasure (P.map G)]
    [IsFiniteMeasure P] (hi : IndepFun (R ∘ G) (L ∘ G) P) :
    IndepFun R L (P.map G) := by
  apply (indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hL.aemeasurable).2
  rw [Measure.map_map (hR.prodMk hL) hG, Measure.map_map hR hG, Measure.map_map hL hG]
  exact hi.map_prod_eq_prod_map_map (hR.comp hG).aemeasurable (hL.comp hG).aemeasurable

private theorem exists_glued_brownian_law (d : ℝ≥0) (hd : 0 < d) (m : ℝ) :
    ∃ W : PathLaw, is_two_sided_brownian d m W := by
  obtain ⟨V, hV, _⟩ := existsUnique_isBrownianReal_eval
  let μ : Measure HalfPath := V
  let P := μ.prod μ
  let G := gluedPath d m
  let R := standardizedHalf d m (fun t => (t : ℝ))
  let L := standardizedHalf d m (fun t => -(t : ℝ))
  have : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (V : Measure HalfPath))
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (μ.prod μ))
  let Q : ProbabilityMeasure (HalfPath × HalfPath) := ⟨P, inferInstance⟩
  let W : PathLaw := Q.map G
  have hG : Measurable G := measurable_gluedPath d m
  have hmap : (W : Measure C(ℝ, ℝ)) = P.map G := ProbabilityMeasure.toMeasure_map Q
  have hfst : MeasurePreserving Prod.fst P μ := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd P μ := measurePreserving_snd
  have hzero := hV.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hright : (fun p t => R t (G p)) =ᵐ[P] fun p t => p.1 t := by
    filter_upwards [hfst.quasiMeasurePreserving.ae hzero] with p hp
    funext t
    change (Real.sqrt (d : ℝ))⁻¹ * (gluedPath d m p t - m * (t : ℝ)) = p.1 t
    rw [gluedPath_nonneg, standardize_glued_value d hd, hp, sub_zero]
  have hleft : (fun p t => L t (G p)) =ᵐ[P] fun p t => p.2 t := by
    filter_upwards [hsnd.quasiMeasurePreserving.ae hzero] with p hp
    funext t
    change (Real.sqrt (d : ℝ))⁻¹ * (gluedPath d m p (-(t : ℝ)) - m * -(t : ℝ)) = p.2 t
    rw [gluedPath_nonpos, standardize_glued_value d hd, hp, sub_zero]
  have hm (time : ℝ≥0 → ℝ) (t : ℝ≥0) : Measurable (standardizedHalf d m time t) :=
    ((ContinuousMap.measurable_eval (time t)).sub_const _).const_mul _
  have hc (time : ℝ≥0 → ℝ) (htime : Continuous time) (f : C(ℝ, ℝ)) :
      Continuous (fun t => standardizedHalf d m time t f) :=
    continuous_const.mul ((f.continuous.comp htime).sub (continuous_const.mul htime))
  have hi : IndepFun Prod.fst Prod.snd P := by
    apply (indepFun_iff_map_prod_eq_prod_map_map hfst.measurable.aemeasurable
      hsnd.measurable.aemeasurable).2
    rw [hfst.map_eq, hsnd.map_eq]
    change P.map id = P
    exact Measure.map_id
  have heval : Measurable (fun (f : HalfPath) (t : ℝ≥0) => f t) :=
    .of_eval fun t => ContinuousMap.measurable_eval t
  have hiRead := hi.comp heval heval
  refine ⟨W, (is_two_sided_brownian_iff_standardized_halves d hd m W).2 ?_⟩
  change IsBrownianReal R (W : Measure C(ℝ, ℝ)) ∧ IsBrownianReal L (W : Measure C(ℝ, ℝ)) ∧
    IndepFun (fun f t => R t f) (fun f t => L t f) (W : Measure C(ℝ, ℝ))
  rw [hmap]
  have : IsProbabilityMeasure (P.map G) := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2
    inferInstance
  exact ⟨glued_readout_isBrownian hG (hm _) (hc _ continuous_subtype_val) hfst
      hV.toIsPreBrownianReal hright,
    glued_readout_isBrownian hG (hm _) (hc _ continuous_subtype_val.neg) hsnd
      hV.toIsPreBrownianReal hleft,
    glued_indepFun_map hG (.of_eval (hm _)) (.of_eval (hm _)) (hiRead.congr hright.symm hleft.symm)⟩

private noncomputable def driftPath (m : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => m * t, continuous_const.mul continuous_id⟩

private theorem dirac_drift_is_two_sided_brownian (m : ℝ) :
    is_two_sided_brownian 0 m (⟨Measure.dirac (driftPath m), inferInstance⟩ : PathLaw) := by
  let f := driftPath m
  have hm (s t : ℝ) : Measurable (fun g : C(ℝ, ℝ) => g t - g s) :=
    (ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)
  refine ⟨?_, ?_, ?_⟩
  · exact (ae_dirac_iff ((ContinuousMap.measurable_eval (0 : ℝ))
      (measurableSet_singleton (0 : ℝ)))).2 (mul_zero m)
  · intro s t _
    change (Measure.dirac f).map (fun g => g t - g s) = _
    rw [Measure.map_dirac' (hm s t), zero_mul, gaussianReal_zero_var]
    exact congrArg Measure.dirac (mul_sub m t s).symm
  · intro k s t _ _
    change iIndepFun (fun i (g : C(ℝ, ℝ)) => g (t i) - g (s i)) (Measure.dirac f)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S A hA
    have hmeas (i : Fin k) (hi : i ∈ S) :
        MeasurableSet ((fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i) :=
      hm (s i) (t i) (hA i hi)
    have hInter := S.measurableSet_biInter hmeas
    rw [Measure.dirac_apply' _ hInter]
    by_cases h : ∀ i ∈ S, f (t i) - f (s i) ∈ A i
    · have hmem : f ∈ ⋂ i ∈ S, (fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i := by
        simpa only [mem_iInter, mem_preimage] using h
      rw [indicator_of_mem hmem]
      symm
      apply Finset.prod_eq_one
      intro i hi
      exact Measure.dirac_apply_of_mem (h i hi)
    · push Not at h
      obtain ⟨i, hi, hnot⟩ := h
      have hmem : f ∉ ⋂ i ∈ S, (fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i :=
        fun hf => hnot (mem_iInter.1 (mem_iInter.1 hf i) hi)
      rw [indicator_of_notMem hmem, Finset.prod_eq_zero hi]
      have hpre : f ∉ (fun g : C(ℝ, ℝ) => g (t i) - g (s i)) ⁻¹' A i := hnot
      rw [Measure.dirac_apply' _ (hmeas i hi), indicator_of_notMem hpre]

private theorem brownian_fieldMarginal_eq {d : ℝ≥0} {m : ℝ} {W V : PathLaw}
    (hW : is_two_sided_brownian d m W) (hV : is_two_sided_brownian d m V)
    {k : ℕ} (a : Fin k → ℝ) :
    FieldProbability.fieldMarginal a W = FieldProbability.fieldMarginal a V := by
  classical
  let J := Finset.univ.image a
  let site (i : Fin k) : J := ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  let read (w : J → ℝ) (i : Fin k) := w (site i)
  let eval (f : C(ℝ, ℝ)) (x : J) := f x
  have hRead : Measurable read := .of_eval fun i => measurable_pi_apply (site i)
  have hEval : Measurable eval := .of_eval fun x : J => ContinuousMap.measurable_eval (x : ℝ)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [FieldProbability.toMeasure_fieldMarginal]
  change (W : Measure C(ℝ, ℝ)).map (read ∘ eval) = (V : Measure C(ℝ, ℝ)).map (read ∘ eval)
  rw [← Measure.map_map hRead hEval, ← Measure.map_map hRead hEval,
    (is_two_sided_brownian_iff_gridLaw d m W).1 hW J,
    (is_two_sided_brownian_iff_gridLaw d m V).1 hV J]

theorem existsUnique_is_two_sided_brownian (d : ℝ≥0) (m : ℝ) :
    ∃! W : PathLaw, is_two_sided_brownian d m W := by
  have hex : ∃ W : PathLaw, is_two_sided_brownian d m W := by
    rcases eq_or_lt_of_le (show 0 ≤ d from zero_le) with hd | hd
    · subst d
      exact ⟨_, dirac_drift_is_two_sided_brownian m⟩
    · exact exists_glued_brownian_law d hd m
  obtain ⟨W, hW⟩ := hex
  refine ⟨W, hW, fun V hV => ?_⟩
  apply FieldProbability.eq_of_fieldMarginal_eq_on_dense (D := univ) dense_univ
  intro k a
  exact brownian_fieldMarginal_eq hV hW (fun i => (a i : ℝ))

/-- The continuous Brownian probability selected from the proved unique law. -/
@[expose] noncomputable def brownianLaw (d : ℝ≥0) (m : ℝ) : PathLaw :=
  Classical.choose (existsUnique_is_two_sided_brownian d m).exists

theorem is_two_sided_brownian_brownianLaw (d : ℝ≥0) (m : ℝ) :
    is_two_sided_brownian d m (brownianLaw d m) :=
  Classical.choose_spec (existsUnique_is_two_sided_brownian d m).exists

theorem eq_brownianLaw_of_is_two_sided_brownian {d : ℝ≥0} {m : ℝ} {W : PathLaw}
    (hW : is_two_sided_brownian d m W) :
    W = brownianLaw d m :=
  (existsUnique_is_two_sided_brownian d m).unique hW (is_two_sided_brownian_brownianLaw d m)

end KPZDirectedLandscape.Brownian
