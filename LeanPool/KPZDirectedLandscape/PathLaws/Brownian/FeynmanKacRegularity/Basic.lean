/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P17FeynmanKacRegularity.IsC12OnClosedSlab
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P17FeynmanKacRegularity.SmoothFeynmanKacData
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKacWeight
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.BI.P17FeynmanKacRegularity.FeynmanKac
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.SpatialIto
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.GaussianIntegration
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Feynman–Kac data, pathwise integrability and positive moments

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Cache the nested derivative operator norm structure before requesting its continuous enorm. -/
noncomputable local instance basicSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

/-- The scalar action on the space of second Fréchet derivatives, fixed before elaboration. -/
noncomputable local instance basicSecondDerivativeNormedSpace {E F : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ≥0) (F timeDeriv : ℝ → E → ℝ) :
    IsC12OnClosedSlab T F timeDeriv ↔
      ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc 0 (T : ℝ) ×ˢ univ) ∧
      (∀ q ∈ Icc 0 (T : ℝ), ContDiff ℝ 2 (F q)) ∧
      ContinuousOn (fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
        (Icc 0 (T : ℝ) ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
        (Icc 0 (T : ℝ) ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × E => timeDeriv p.1 p.2) (Icc 0 (T : ℝ) ×ˢ univ) ∧
      (∀ q ∈ Icc 0 (T : ℝ), ∀ x,
        HasDerivWithinAt (fun r => F r x) (timeDeriv q x) (Icc 0 (T : ℝ)) q) := Iff.rfl

example {ι : Type*} [Fintype ι] (D : SmoothFeynmanKacData ι)
    (q : ℝ≥0) (x : EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)) :
    feynmanKacWeight D q x w =
      Real.exp ((∫ u : Iic q, D.potential (x + brownianVectorEval u.val w)
        ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w)) := rfl

example {ι : Type*} [Fintype ι] (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    feynmanKac μ D q x =
      ∫⁻ w, ENNReal.ofReal
        (Real.exp ((∫ u : Iic q, D.potential (x + brownianVectorEval u.val w)
          ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w))) ∂μ := rfl

/-- The time integral in the literal weight exists on every continuous path,
including at a zero horizon. This is the pathwise integrability in [BI-4.5]. -/
theorem feynmanKac_time_integrable_provider {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι)
    (w : ι → C(ℝ≥0, ℝ)) :
    Integrable (fun u : Iic q => D.potential (x + brownianVectorEval u.val w))
      (occupationTimeMeasure q) := by
  -- Continuous translated paths on the compact time carrier are integrable.
  have hpath : Continuous (fun u : Iic q => brownianVectorEval u.val w) :=
    continuous_brownianVectorEval.comp (continuous_subtypeVal.prodMk continuous_const)
  have hm : AEStronglyMeasurable
      (fun u : Iic q => D.potential (x + brownianVectorEval u.val w))
      (occupationTimeMeasure q) :=
    (D.potential.continuous.comp (continuous_const.add hpath)).aestronglyMeasurable
  exact (integrable_const (D.derivativeBound : ℝ)).mono' hm
    (Filter.Eventually.of_forall fun u => D.potential_bound _)

/-- Equal potential and terminal log reward give the same literal path weight,
independently of the bounds used to package the data; [BI-4.5]. -/
theorem feynmanKacWeight_congr {ι : Type*} [Fintype ι]
    {D D' : SmoothFeynmanKacData ι}
    (hV : ∀ y, D.potential y = D'.potential y)
    (hG : ∀ y, D.terminalLog y = D'.terminalLog y)
    (q : ℝ≥0) (x : EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)) :
    feynmanKacWeight D q x w = feynmanKacWeight D' q x w := by
  simp only [feynmanKacWeight, hV, hG]

/-- Equal coefficients give the same nonnegative Feynman–Kac expectation for
the same path law, time and start; [BI-4.5]. -/
theorem feynmanKac_congr {ι : Type*} [Fintype ι]
    {D D' : SmoothFeynmanKacData ι}
    (hV : ∀ y, D.potential y = D'.potential y)
    (hG : ∀ y, D.terminalLog y = D'.terminalLog y)
    (μ : Measure (ι → C(ℝ≥0, ℝ))) (q : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    feynmanKac μ D q x = feynmanKac μ D' q x := by
  exact lintegral_congr fun w => congrArg ENNReal.ofReal (feynmanKacWeight_congr hV hG q x w)

namespace FeynmanKacRegularityInternal

/-- Brownian vector evaluation is jointly continuous in time and path; [BI-4.5]. -/
theorem continuous_vector_eval {ι : Type*} :
    Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => brownianVectorEval p.1 p.2) := by
  exact continuous_brownianVectorEval

end FeynmanKacRegularityInternal

open FeynmanKacRegularityInternal

private theorem measurable_feynmanKacWeight {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι) :
    Measurable (feynmanKacWeight D q x) := by
  -- Joint continuity of path evaluations makes the running integral measurable.
  have he : Continuous (fun p : (ι → C(ℝ≥0, ℝ)) × Iic q =>
      brownianVectorEval p.2.val p.1) :=
    continuous_vector_eval.comp ((continuous_subtypeVal.comp continuous_snd).prodMk
      continuous_fst)
  have hi : StronglyMeasurable (fun w : ι → C(ℝ≥0, ℝ) =>
      ∫ u : Iic q, D.potential (x + brownianVectorEval u.val w) ∂occupationTimeMeasure q) :=
    (D.potential.continuous.comp (continuous_const.add he)).stronglyMeasurable.integral_prod_right'
  have ht : Continuous (fun w : ι → C(ℝ≥0, ℝ) => brownianVectorEval q w) :=
    continuous_vector_eval.comp (continuous_const.prodMk continuous_id)
  exact (hi.measurable.add (D.terminalLog.continuous.comp
    (continuous_const.add ht)).measurable).exp

namespace FeynmanKacRegularityInternal

/-- Each Brownian coordinate has its centered endpoint Gaussian law; [BI-4.5]. -/
theorem brownian_coordinate_hasLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (i : ι) :
    HasLaw (fun w => w i q) (gaussianReal 0 q) μ := by
  -- The pinned initial vector turns the increment law into the endpoint law.
  have hv : HasLaw (brownianVectorEval q)
      (multivariateGaussian 0 ((q : ℝ) • (1 : Matrix ι ι ℝ))) μ := by
    have h := hB.hasLaw_sub ⟨0, T.val_nonneg⟩ ⟨q, hq⟩ (show (0 : ℝ≥0) ≤ q from zero_le)
    simp only [NNReal.coe_zero, sub_zero] at h
    apply h.congr
    filter_upwards [hB.zero] with w hw
    simp only [hw, sub_zero]
  have h := (measurePreserving_eval_multivariateGaussian
    (Matrix.PosSemidef.one.smul q.val_nonneg) (i := i)).hasLaw.comp hv
  simp only [Function.comp_def, PiLp.zero_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at h
  convert! h using 1
  exact congrArg (gaussianReal 0) Real.toNNReal_coe.symm

end FeynmanKacRegularityInternal

namespace FeynmanKacRegularityInternal

/-- The running bound and terminal growth bound control the exponent of the weight; [BI-4.5]. -/
theorem feynmanKacWeight_log_bound {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) (q : ℝ≥0) (x : EuclideanSpace ℝ ι)
    (w : ι → C(ℝ≥0, ℝ)) :
    (∫ u : Iic q, D.potential (x + brownianVectorEval u.val w)
      ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w) ≤
      (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) +
        D.growthIntercept + D.growthRate * ∑ i, |x i| +
          D.growthRate * ∑ i, |w i q| := by
  -- Bounded potential and linear terminal growth give the exponential envelope.
  have hi := integral_mono (feynmanKac_time_integrable_provider D q x w)
    (integrable_const (D.derivativeBound : ℝ))
    (fun u => (le_abs_self _).trans (D.potential_bound _))
  have hg := (le_abs_self _).trans (D.terminalLog_growth (x + brownianVectorEval q w))
  have hs : (∑ i, |(x + brownianVectorEval q w) i|) ≤
      (∑ i, |x i|) + ∑ i, |w i q| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => abs_add_le (x i) (w i q)
  have hmul := mul_le_mul_of_nonneg_left hs D.growthRate.val_nonneg
  rw [mul_add] at hmul
  calc
    _ ≤ (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) +
        (D.growthIntercept + D.growthRate * ∑ i, |(x + brownianVectorEval q w) i|) :=
      add_le_add hi hg
    _ ≤ (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) +
        (D.growthIntercept + (D.growthRate * ∑ i, |x i| + D.growthRate * ∑ i, |w i q|)) :=
      add_le_add_right (add_le_add_right hmul _) _
    _ = _ := by ring

end FeynmanKacRegularityInternal

private theorem integrable_feynmanKacWeight_rpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) (p : ℝ) (hp : 0 ≤ p) :
    Integrable (fun w => (feynmanKacWeight D q x w) ^ p) μ := by
  let := hB.probability
  let c := (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) +
    D.growthIntercept + D.growthRate * ∑ i, |x i|
  have hi := (FeynmanKacRegularityAux.integrable_exp_sum_abs μ
    (fun i w => w i q) (fun _ => q) (brownian_coordinate_hasLaw hB q hq)
    (p * D.growthRate)).const_mul (Real.exp (p * c))
  have hm : AEStronglyMeasurable (fun w => (feynmanKacWeight D q x w) ^ p) μ :=
    ((measurable_feynmanKacWeight D q x).pow_const p).aestronglyMeasurable
  refine hi.mono' hm (Filter.Eventually.of_forall fun w => ?_)
  rw [feynmanKacWeight, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos _) p),
    ← Real.exp_mul, mul_comm _ p, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (feynmanKacWeight_log_bound D q x w) hp
  simpa only [c, mul_add, mul_assoc] using h

/-- Brownian maximum exponential moments give positivity, finiteness and all
positive moments of the literal weight, including at time zero; [BI-4.5]. -/
theorem feynmanKac_integrable_pos_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) :
    Integrable (feynmanKacWeight D q x) μ ∧
    (∀ p : ℝ, 0 < p → MemLp (feynmanKacWeight D q x) (ENNReal.ofReal p) μ) ∧
    0 < feynmanKac μ D q x ∧ feynmanKac μ D q x ≠ ∞ ∧
    (feynmanKac μ D q x).toReal = ∫ w, feynmanKacWeight D q x w ∂μ := by
  let := hB.probability
  -- Gaussian exponential domination makes the weight and every positive power integrable.
  have hi : Integrable (feynmanKacWeight D q x) μ := by
    simpa only [Real.rpow_one] using
      integrable_feynmanKacWeight_rpow D hB q hq x 1 zero_le_one
  have hm (p : ℝ) (hp : 0 < p) :
      MemLp (feynmanKacWeight D q x) (ENNReal.ofReal p) μ := by
    apply (integrable_norm_rpow_iff hi.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs, feynmanKacWeight,
      abs_of_pos (Real.exp_pos _)] using
        integrable_feynmanKacWeight_rpow D hB q hq x p hp.le
  -- Identify the nonnegative integral before extracting finiteness and positivity.
  have hnonneg : 0 ≤ᵐ[μ] feynmanKacWeight D q x :=
    Filter.Eventually.of_forall fun w => (Real.exp_pos _).le
  have he : feynmanKac μ D q x = ENNReal.ofReal (∫ w, feynmanKacWeight D q x w ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal hi hnonneg).symm
  have hpos : 0 < ∫ w, feynmanKacWeight D q x w ∂μ := integral_exp_pos hi
  refine ⟨hi, hm, ?_, ?_, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_pos.mpr hpos
  · rw [he]
    exact ENNReal.ofReal_ne_top
  · rw [he, ENNReal.toReal_ofReal hpos.le]

namespace FeynmanKacRegularityInternal

/-- At zero time the Brownian expectation is the exponential terminal weight; [BI-4.5]. -/
theorem feynmanKac_initial_value {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (x : EuclideanSpace ℝ ι) : (feynmanKac μ D 0 x).toReal = Real.exp (D.terminalLog x) := by
  let := hB.probability
  rw [(feynmanKac_integrable_pos_provider μ ℱ T D hB 0 T.val_nonneg x).2.2.2.2]
  calc
    _ = ∫ _w, Real.exp (D.terminalLog x) ∂μ := integral_congr_ae (by
      filter_upwards [hB.zero] with w hw
      simp only [feynmanKacWeight, OccupationExponential.occupationTimeMeasure_zero,
        integral_zero_measure, zero_add, hw, add_zero])
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

end FeynmanKacRegularityInternal

/-- Nonnegative potential and terminal log weight give the lower bound one
for the partition, as used for the repaired tilt in [BI-4.5] and [BI-4.6]. -/
theorem one_le_feynmanKac_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (hV : ∀ x, 0 ≤ D.potential x) (hG : ∀ x, 0 ≤ D.terminalLog x)
    (q : ℝ≥0) (hq : q ≤ T) (x : EuclideanSpace ℝ ι) :
    feynmanKac μ D q x ≠ ∞ ∧ 1 ≤ (feynmanKac μ D q x).toReal := by
  let := hB.probability
  obtain ⟨hi, _, _, hfinite, he⟩ := feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x
  -- Both terms in the exponent are nonnegative on every path.
  have hw (w : ι → C(ℝ≥0, ℝ)) : 1 ≤ feynmanKacWeight D q x w := by
    apply Real.one_le_exp_iff.mpr
    exact add_nonneg (integral_nonneg fun u => hV _) (hG _)
  have hl := integral_mono (integrable_const (1 : ℝ)) hi hw
  refine ⟨hfinite, ?_⟩
  rw [he]
  simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] using hl

end PathLaws
