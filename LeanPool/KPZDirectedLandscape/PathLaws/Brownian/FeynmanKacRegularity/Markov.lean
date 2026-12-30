/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.Basic

/-!
# Feynman–Kac Markov splitting and conditional expectation

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The nested operator norm used to differentiate the Markov semigroup formula twice. -/
noncomputable local instance markovSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

/-- The scalar action on second derivatives in the Markov semigroup argument. -/
noncomputable local instance markovSecondDerivativeNormedSpace {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

private theorem feynmanKacWeight_split {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (s q : ℝ≥0) (x : EuclideanSpace ℝ ι)
    (w : ι → C(ℝ≥0, ℝ)) :
    Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
      ∂occupationTimeMeasure s) *
      FeynmanKacRegularityAux.continuousPathWeight D.potential D.terminalLog q
        (x + brownianVectorEval s w) (FeynmanKacRegularityAux.vectorIncrementPathOn s q w) =
      feynmanKacWeight D (s + q) x w := by
  -- Split the running integral into its prefix and translated suffix.
  have hs : (⟨s, (show s ≤ s + q from le_self_add)⟩ : Iic (s + q)) ≤
      ⟨s + q, le_rfl⟩ := (show s ≤ s + q from le_self_add)
  have h := FeynmanKacRegularityAux.integral_prefix_add_interval
    (fun u : Iic (s + q) => D.potential (x + brownianVectorEval u.val w))
    (feynmanKac_time_integrable_provider D (s + q) x w)
    ⟨s, (show s ≤ s + q from le_self_add)⟩ ⟨s + q, le_rfl⟩ hs
  have hsplit :
      (∫ u : Iic (s + q), D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure (s + q)) =
      (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w) ∂occupationTimeMeasure s) +
      ∫ u : Iic q, D.potential (x + brownianVectorEval (s + u.val) w)
        ∂occupationTimeMeasure q := by
    convert! h using 1
    simp only [OccupationExponential.prefixTime, OccupationExponential.intervalTime]
    exact congrArg (fun r : ℝ≥0 =>
      (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w) ∂occupationTimeMeasure s) +
      ∫ u : Iic r, D.potential (x + brownianVectorEval (s + u.val) w)
        ∂occupationTimeMeasure r) (add_tsub_cancel_left s q).symm
  -- Translating by the current position cancels the increment's starting value.
  have hx (u : ℝ≥0) :
      (x + brownianVectorEval s w) + (brownianVectorEval u w - brownianVectorEval s w) =
        x + brownianVectorEval u w := by abel
  rw [FeynmanKacRegularityAux.continuousPathWeight_increment]
  simp_rw [hx]
  rw [feynmanKacWeight, hsplit, ← Real.exp_add, add_assoc]

private theorem feynmanKac_condExp_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (s q : ℝ≥0) (hsq : s + q ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (fun w =>
      Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure s) *
      (feynmanKac μ D q (x + brownianVectorEval s w)).toReal) μ ∧
    μ[feynmanKacWeight D (s + q) x | ℱ s] =ᵐ[μ] fun w =>
      Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure s) *
      (feynmanKac μ D q (x + brownianVectorEval s w)).toReal := by
  let := hB.probability
  have hs : s ≤ T := (show s ≤ s + q from le_self_add).trans hsq
  have hq : q ≤ T := (show q ≤ s + q from le_add_self).trans hsq
  let U (w : ι → C(ℝ≥0, ℝ)) :=
    (x + brownianVectorEval s w,
      ∫ u : Iic s, D.potential (x + brownianVectorEval u.val w) ∂occupationTimeMeasure s)
  let Z := FeynmanKacRegularityAux.vectorIncrementPathOn (ι := ι) s q
  let f : (EuclideanSpace ℝ ι × ℝ) × C(Iic q, EuclideanSpace ℝ ι) → ℝ :=
    fun p => Real.exp p.1.2 * FeynmanKacRegularityAux.continuousPathWeight
      D.potential D.terminalLog q p.1.1 p.2
  -- The past argument contains both the current position and the running integral.
  have hpast : Measurable[ℱ s] (FeynmanKacRegularityAux.vectorPathOn (ι := ι) s) := by
    let : MeasurableSpace (ι → C(ℝ≥0, ℝ)) := ℱ s
    exact ContinuousMap.measurable_iff_eval.2 fun u =>
      (hB.adapted ⟨u.val, u.property.trans hs⟩).mono (ℱ.mono u.property) le_rfl
  have hU : Measurable[ℱ s] U :=
    (measurable_const.add (hB.adapted ⟨s, hs⟩)).prodMk
      ((FeynmanKacRegularityAux.measurable_continuousPathIntegral D.potential s x).comp hpast)
  have hZ := FeynmanKacRegularityAux.measurable_vectorIncrementPathOn (ι := ι) s q
  obtain ⟨hlaw, hindep⟩ := FeynmanKacRegularityAux.vectorIncrementPathOn_law_indep hB s q hsq
  have hf : Measurable f :=
    measurable_fst.snd.exp.mul ((FeynmanKacRegularityAux.measurable_continuousPathWeight
      D.potential D.terminalLog q).comp (measurable_fst.fst.prodMk measurable_snd))
  have hf0 (p) : 0 ≤ f p := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
  -- The pathwise time split identifies the integrable terminal test exactly.
  have htest : (fun w => f (U w, Z w)) = feynmanKacWeight D (s + q) x :=
    funext fun w => feynmanKacWeight_split D s q x w
  have hint : Integrable (fun w => f (U w, Z w)) μ := by
    rw [htest]
    exact (feynmanKac_integrable_pos_provider μ ℱ T D hB (s + q) hsq x).1
  have hsectionlaw (a : EuclideanSpace ℝ ι × ℝ) :
      IdentDistrib (fun w => f (a, Z w))
        (fun w => Real.exp a.2 * feynmanKacWeight D q a.1 w) μ μ :=
    hlaw.comp (hf.comp (measurable_const.prodMk measurable_id))
  have hsections (a : EuclideanSpace ℝ ι × ℝ) :
      Integrable (fun z => f (a, z)) (μ.map Z) := by
    apply (integrable_map_measure (hf.comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable hZ.aemeasurable).mpr
    exact (hsectionlaw a).symm.integrable_snd
      ((feynmanKac_integrable_pos_provider μ ℱ T D hB q hq a.1).1.const_mul _)
  -- Condition on the specified past and integrate the independent future path.
  have hc := FeynmanKacRegularityAux.condExp_freeze_independent_nonneg
    (ℱ.le s) hU hZ hindep f hf hf0 hint hsections
  rw [htest] at hc
  have hvalue (w : ι → C(ℝ≥0, ℝ)) :
      (∫ z, f (U w, z) ∂μ.map Z) =
        Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
          ∂occupationTimeMeasure s) *
        (feynmanKac μ D q (x + brownianVectorEval s w)).toReal := by
    rw [integral_map (μ := μ) (φ := Z) (f := fun z => f (U w, z)) hZ.aemeasurable
      ((hf.comp (measurable_const.prodMk measurable_id) :
        Measurable (fun z => f (U w, z))).aestronglyMeasurable)]
    rw [(hsectionlaw (U w)).integral_eq, integral_const_mul]
    exact congrArg (fun r => Real.exp (U w).2 * r)
      (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq (U w).1).2.2.2.2.symm
  have hresult := hc.trans (Filter.Eventually.of_forall hvalue)
  exact ⟨integrable_condExp.congr hresult, hresult⟩

/-- The Markov splitting of the literal Feynman–Kac expectation at an arbitrary
deterministic time, with the endpoint cases included; [BI-4.5]. -/
theorem feynmanKac_markov_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (s q : ℝ≥0) (hsq : s + q ≤ T) (x : EuclideanSpace ℝ ι) :
    feynmanKac μ D (s + q) x ≠ ∞ ∧
    (∀ y, feynmanKac μ D q y ≠ ∞) ∧
    (∀ w, Integrable (fun u : Iic s => D.potential (x + brownianVectorEval u.val w))
      (occupationTimeMeasure s)) ∧
    Integrable (fun w =>
      Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure s) *
      (feynmanKac μ D q (x + brownianVectorEval s w)).toReal) μ ∧
    (feynmanKac μ D (s + q) x).toReal =
      ∫ w, Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure s) *
        (feynmanKac μ D q (x + brownianVectorEval s w)).toReal ∂μ := by
  let := hB.probability
  have hq : q ≤ T := (show q ≤ s + q from le_add_self).trans hsq
  obtain ⟨hint, hcond⟩ := feynmanKac_condExp_split D hB s q hsq x
  obtain ⟨_, _, _, hfinite, he⟩ :=
    feynmanKac_integrable_pos_provider μ ℱ T D hB (s + q) hsq x
  -- Integrate the conditional-expectation identity to obtain Markov splitting.
  refine ⟨hfinite, fun y =>
    (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y).2.2.2.1,
    fun w => feynmanKac_time_integrable_provider D s x w, hint, ?_⟩
  calc
    _ = ∫ w, feynmanKacWeight D (s + q) x w ∂μ := he
    _ = ∫ w, μ[feynmanKacWeight D (s + q) x | ℱ s] w ∂μ :=
      (integral_condExp (ℱ.le s)).symm
    _ = _ := integral_congr_ae hcond

/-- Conditioning the terminal weight on the specified Brownian past gives
the explicit density numerator in [BI-4.5]. This supplies its true martingale
identification without a Novikov assumption or a change-of-measure premise. -/
theorem feynmanKac_condExp_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (s : ℝ≥0) (hs : s ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (feynmanKacWeight D T x) μ ∧
    (∀ y, feynmanKac μ D (T - s) y ≠ ∞) ∧
    (∀ w, Integrable (fun u : Iic s => D.potential (x + brownianVectorEval u.val w))
      (occupationTimeMeasure s)) ∧
    Integrable (fun w =>
      Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure s) *
      (feynmanKac μ D (T - s) (x + brownianVectorEval s w)).toReal) μ ∧
    μ[feynmanKacWeight D T x | ℱ s] =ᵐ[μ]
      fun w => Real.exp (∫ u : Iic s, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure s) *
        (feynmanKac μ D (T - s) (x + brownianVectorEval s w)).toReal := by
  have hsum : s + (T - s) = T := add_tsub_cancel_of_le hs
  obtain ⟨hint, hcond⟩ := feynmanKac_condExp_split D hB s (T - s) hsum.le x
  -- The remaining horizon is exactly T - s, including both endpoints.
  refine ⟨(feynmanKac_integrable_pos_provider μ ℱ T D hB T le_rfl x).1,
    fun y => (feynmanKac_integrable_pos_provider μ ℱ T D hB (T - s)
      tsub_le_self y).2.2.2.1,
    fun w => feynmanKac_time_integrable_provider D s x w, hint, ?_⟩
  simpa only [hsum] using hcond

end PathLaws
