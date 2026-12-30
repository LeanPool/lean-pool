/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.Basic

/-!
# First and second spatial derivatives of Feynman–Kac expectations

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The operator norm on the second spatial derivative of the Feynman–Kac functional. -/
noncomputable local instance spatialDerivativesSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

/-- The real normed-space structure on the second spatial derivative operators. -/
noncomputable local instance spatialDerivativesSecondDerivativeNormedSpace {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

namespace FeynmanKacRegularityInternal

/-- Local domination permits twice differentiating the literal weight expectation; [BI-4.5]. -/
theorem feynmanKac_integral_derivatives {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (q : ℝ≥0) (hq : q ≤ T) :
    (∀ x, Integrable (fun w => fderiv ℝ (fun y => feynmanKacWeight D q y w) x) μ ∧
      Integrable (fun w => fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D q y w)) x) μ) ∧
    ContDiff ℝ 2 (fun x => ∫ w, feynmanKacWeight D q x w ∂μ) ∧
    (∀ x, fderiv ℝ (fun y => ∫ w, feynmanKacWeight D q y w ∂μ) x =
      ∫ w, fderiv ℝ (fun y => feynmanKacWeight D q y w) x ∂μ) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (fun y => ∫ w, feynmanKacWeight D q y w ∂μ)) x =
      ∫ w, fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D q y w)) x ∂μ) ∧
    ∃ c : ℝ, 0 ≤ c ∧
      c = (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) + D.derivativeBound ∧
      ∀ x, ‖fderiv ℝ (fun y => ∫ w, feynmanKacWeight D q y w ∂μ) x‖ ≤
          (∫ w, feynmanKacWeight D q x w ∂μ) * c ∧
        ‖fderiv ℝ (fderiv ℝ (fun y => ∫ w, feynmanKacWeight D q y w ∂μ)) x‖ ≤
          (∫ w, feynmanKacWeight D q x w ∂μ) * (c + c * c) := by
  let W := fun x w => feynmanKacWeight D q x w
  let L := fun x w => (∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w)
    ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w)
  let M := fun x w => (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
    (x + brownianVectorEval u.val w) ∂occupationTimeMeasure q) +
      fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w)
  let A := fun x w => (∫ u : Iic q, D.potential (x + brownianVectorEval u.val w)
    ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w)
  let c : ℝ := (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) + D.derivativeBound
  have hc : 0 ≤ c := add_nonneg (integral_nonneg fun _ => D.derivativeBound.val_nonneg)
      D.derivativeBound.val_nonneg
  let hpath := FeynmanKacRegularityAux.vectorPathOn (ι := ι) q
  have hV' : ContDiff ℝ 1 (fderiv ℝ D.potential) := D.potential_smooth.fderiv_right (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ D.terminalLog) := D.terminalLog_smooth.fderiv_right (by
    norm_num)
  have hdA (x w) : HasFDerivAt (fun y => A y w) (L x w) x := by
    have ht := (FeynmanKacRegularityAux.hasFDerivAt_time_integral_translate D.potential
      (D.potential_smooth.of_le (by norm_num)) D.derivativeBound D.potential_fderiv_bound q (hpath
        w) x).2.2
    have hg := (D.terminalLog_smooth.differentiable (by norm_num)
      (x + brownianVectorEval q w)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (brownianVectorEval q w))
    convert! ht.add hg using 1
  have hdL (x w) : HasFDerivAt (fun y => L y w) (M x w) x := by
    have ht := (FeynmanKacRegularityAux.hasFDerivAt_time_integral_translate
      (fderiv ℝ D.potential) hV' D.derivativeBound D.potential_second_bound q (hpath w) x).2.2
    have hg := (hG'.differentiable one_ne_zero (x + brownianVectorEval q w)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (brownianVectorEval q w))
    convert! ht.add hg using 1
  have hdW (x w) : HasFDerivAt (fun y => W y w) (W x w • L x w) x := (hdA x w).exp
  have heq (w) : fderiv ℝ (fun y => W y w) = fun y => W y w • L y w :=
    funext fun x => (hdW x w).fderiv
  have heq2 (x w) : fderiv ℝ (fderiv ℝ (fun y => W y w)) x =
      W x w • (M x w + (L x w).smulRight (L x w)) := by
    rw [heq w]
    convert! ((hdW x w).smul (hdL x w)).fderiv using 1
    ext v z
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_add]
    ring
  have hcw (w) : ContDiff ℝ 2 (fun x => W x w) := by
    convert! (FeynmanKacRegularityAux.continuousPathWeight_spatial D.potential D.terminalLog
      D.potential_smooth D.terminalLog_smooth D.derivativeBound
      D.potential_fderiv_bound D.potential_second_bound q (hpath w)).2.1 using 1
  -- Bounded log derivatives give fixed-scale operator bounds on every path.
  have hLbound (x w) : ‖L x w‖ ≤ c :=
    (norm_add_le _ _).trans (add_le_add
      (norm_integral_le_of_norm_le (integrable_const (D.derivativeBound : ℝ))
        (Filter.Eventually.of_forall fun u => D.potential_fderiv_bound _))
      (D.terminalLog_fderiv_bound _))
  have hMbound (x w) : ‖M x w‖ ≤ c :=
    (norm_add_le _ _).trans (add_le_add
      (norm_integral_le_of_norm_le (integrable_const (D.derivativeBound : ℝ))
        (Filter.Eventually.of_forall fun u => D.potential_second_bound _))
      (D.terminalLog_second_bound _))
  have hnorm (x w) : ‖fderiv ℝ (fun y => W y w) x‖ ≤ W x w * c ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => W y w)) x‖ ≤ W x w * (c + c * c) := by
    have hp : 0 ≤ W x w := (Real.exp_pos _).le
    constructor
    · rw [congrFun (heq w) x, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left (hLbound x w) hp
    · rw [heq2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
      apply mul_le_mul_of_nonneg_left _ hp
      exact (norm_add_le _ _).trans (add_le_add (hMbound x w) (by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hLbound x w) (hLbound x w) (norm_nonneg _) hc))
  -- Joint continuity follows by dominated time integration of bounded derivatives.
  have he (u : Iic q) : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) =>
      p.1 + brownianVectorEval u.val p.2) :=
    continuous_fst.add (continuous_vector_eval.comp (continuous_const.prodMk continuous_snd))
  have heT : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) =>
      p.1 + brownianVectorEval q p.2) :=
    continuous_fst.add (continuous_vector_eval.comp (continuous_const.prodMk continuous_snd))
  have hrun (φ : EuclideanSpace ℝ ι → ℝ) (hφ : Continuous φ) (hb : ∀ y, ‖φ y‖ ≤ D.derivativeBound) :
      Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) =>
        ∫ u : Iic q, φ (p.1 + brownianVectorEval u.val p.2) ∂occupationTimeMeasure q) :=
    continuous_of_dominated
      (fun p => (hφ.comp (continuous_const.add (hpath p.2).continuous)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun u => hb _) (integrable_const _)
      (Filter.Eventually.of_forall fun u => hφ.comp (he u))
  have hcW : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) => W p.1 p.2) :=
    Real.continuous_exp.comp ((hrun D.potential D.potential.continuous D.potential_bound).add
      (D.terminalLog.continuous.comp heT))
  have hcL : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) => L p.1 p.2) := by
    apply Continuous.add _ ((D.terminalLog_smooth.continuous_fderiv (by norm_num)).comp heT)
    exact continuous_of_dominated
      (fun p => ((D.potential_smooth.continuous_fderiv (by norm_num)).comp
        (continuous_const.add (hpath p.2).continuous)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun u => D.potential_fderiv_bound _)
      (integrable_const _) (Filter.Eventually.of_forall fun u =>
        (D.potential_smooth.continuous_fderiv (by norm_num)).comp (he u))
  have hcM : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) => M p.1 p.2) := by
    apply Continuous.add _ ((hG'.continuous_fderiv one_ne_zero).comp heT)
    exact continuous_of_dominated
      (fun p => ((hV'.continuous_fderiv one_ne_zero).comp
        (continuous_const.add (hpath p.2).continuous)).aestronglyMeasurable)
      (fun p => Filter.Eventually.of_forall fun u => D.potential_second_bound _)
      (integrable_const _) (Filter.Eventually.of_forall fun u =>
        (hV'.continuous_fderiv one_ne_zero).comp (he u))
  have hc1 : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) =>
      fderiv ℝ (fun y => W y p.2) p.1) := by
    simp only [heq]
    exact hcW.smul hcL
  have hc2 : Continuous (fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) =>
      fderiv ℝ (fderiv ℝ (fun y => W y p.2)) p.1) := by
    simp only [heq2]
    exact hcW.smul (hcM.add
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι →L[ℝ] ℝ)).continuous.comp hcL).clm_apply hcL))
  have hdom : ∀ x, ∃ g : (ι → C(ℝ≥0, ℝ)) → ℝ, Integrable g μ ∧
      ∀ y ∈ Metric.ball x 1, ∀ w, ‖fderiv ℝ (fun z => W z w) y‖ ≤ g w ∧
        ‖fderiv ℝ (fderiv ℝ (fun z => W z w)) y‖ ≤ g w := by
    intro x
    let g := fun w => W x w * (Real.exp c * (c + c * c + 1))
    refine ⟨g, (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).1.mul_const _, ?_⟩
    intro y hy w
    have hdist : ‖y - x‖ ≤ 1 := (Metric.mem_ball.mp hy).le
    have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => (hdA z w).differentiableAt)
      (fun z _ => (hdA z w).fderiv ▸ hLbound z w) (convex_univ : Convex ℝ (univ : Set
        (EuclideanSpace ℝ ι)))
      (mem_univ x) (mem_univ y)
    have hA : A y w ≤ A x w + c := by
      have hn := (le_abs_self (A y w - A x w)).trans
        (hdiff.trans (mul_le_mul_of_nonneg_left hdist hc))
      linarith only [hn]
    have hWy : W y w ≤ W x w * Real.exp c := by
      rw [show W y w = Real.exp (A y w) from rfl,
        show W x w = Real.exp (A x w) from rfl, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hA
    have hp : 0 ≤ W x w * Real.exp c := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    constructor
    · calc
        _ ≤ W y w * c := (hnorm y w).1
        _ ≤ (W x w * Real.exp c) * c := mul_le_mul_of_nonneg_right hWy hc
        _ ≤ (W x w * Real.exp c) * (c + c * c + 1) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg c]) hp
        _ = g w := by dsimp only [g]; ring
    · calc
        _ ≤ W y w * (c + c * c) := (hnorm y w).2
        _ ≤ (W x w * Real.exp c) * (c + c * c) :=
          mul_le_mul_of_nonneg_right hWy (add_nonneg hc (mul_nonneg hc hc))
        _ ≤ (W x w * Real.exp c) * (c + c * c + 1) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hp
        _ = g w := by dsimp only [g]; ring
  obtain ⟨hint, hcd, hd, hd'⟩ := FeynmanKacRegularityAux.contDiff_two_integral_of_dominated μ W hcw
    (fun x => (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).1)
    (fun x => (hc1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => (hc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) hdom
  refine ⟨hint, hcd, hd, hd', c, hc, rfl, ?_⟩
  intro x
  have hi := (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).1
  constructor
  · rw [hd x]
    exact (norm_integral_le_of_norm_le (hi.mul_const c)
      (Filter.Eventually.of_forall fun w => (hnorm x w).1)).trans_eq (integral_mul_const c _)
  · rw [hd' x]
    exact (norm_integral_le_of_norm_le (hi.mul_const (c + c * c))
      (Filter.Eventually.of_forall fun w => (hnorm x w).2)).trans_eq (integral_mul_const _ _)

end FeynmanKacRegularityInternal

/-- Spatial first and second derivatives pass through the literal Brownian
expectation. All the time and probability integrals in these formulas are
integrable. This follows the translated-path differentiation in [BI-4.5]. -/
theorem feynmanKac_spatial_derivatives_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (q : ℝ≥0) (hq : q ≤ T) (x v z : EuclideanSpace ℝ ι) :
    (∀ y, feynmanKac μ D q y ≠ ∞) ∧
    ContDiff ℝ 2 (fun y => (feynmanKac μ D q y).toReal) ∧
    (∀ w, Integrable
      (fun u : Iic q => fderiv ℝ D.potential (x + brownianVectorEval u.val w) v)
      (occupationTimeMeasure q)) ∧
    (∀ w, Integrable
      (fun u : Iic q => fderiv ℝ D.potential (x + brownianVectorEval u.val w) z)
      (occupationTimeMeasure q)) ∧
    (∀ w, Integrable (fun u : Iic q =>
      fderiv ℝ (fderiv ℝ D.potential) (x + brownianVectorEval u.val w) v z)
      (occupationTimeMeasure q)) ∧
    Integrable (fun w => feynmanKacWeight D q x w *
      ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) v
        ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v)) μ ∧
    fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x v =
      ∫ w, feynmanKacWeight D q x w *
        ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) v
          ∂occupationTimeMeasure q) +
          fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) ∂μ ∧
    Integrable (fun w => feynmanKacWeight D q x w *
      (((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) v
          ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) *
        ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) z
          ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) z) +
        (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
          (x + brownianVectorEval u.val w) v z ∂occupationTimeMeasure q) +
        fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w) v z)) μ ∧
    fderiv ℝ (fderiv ℝ (fun y => (feynmanKac μ D q y).toReal)) x v z =
      ∫ w, feynmanKacWeight D q x w *
        (((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) v
            ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) *
          ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) z
            ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) z) +
          (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
            (x + brownianVectorEval u.val w) v z ∂occupationTimeMeasure q) +
          fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w) v z) ∂μ := by
  let P := FeynmanKacRegularityAux.vectorPathOn (ι := ι) q
  have hp (w) := FeynmanKacRegularityAux.continuousPathWeight_spatial
    D.potential D.terminalLog D.potential_smooth D.terminalLog_smooth D.derivativeBound
    D.potential_fderiv_bound D.potential_second_bound q (P w)
  have hs (w) := FeynmanKacRegularityAux.continuousPathWeight_second
    D.potential D.terminalLog D.potential_smooth D.terminalLog_smooth D.derivativeBound
    D.potential_fderiv_bound D.potential_second_bound q (P w)
  -- The nonnegative partition is finite and equals its ordinary expectation everywhere.
  have he : (fun y => (feynmanKac μ D q y).toReal) =
      (fun y => ∫ w, feynmanKacWeight D q y w ∂μ) :=
    funext fun y => (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y).2.2.2.2
  obtain ⟨hint, hc, hd, hd', _⟩ := feynmanKac_integral_derivatives D hB q hq
  have hfirst (w) := (hp w).2.2 x v |>.2
  have hsecond (w) := (hs w).2 x v z |>.2
  have hv := (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hint x).1
  have hv' : Integrable (fun w =>
      fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D q y w)) x v) μ :=
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ ι →L[ℝ] ℝ) v).integrable_comp (hint x).2
  have hvz := (ContinuousLinearMap.apply ℝ ℝ z).integrable_comp hv'
  have hfirst' (w) : fderiv ℝ (fun y => feynmanKacWeight D q y w) x v =
      feynmanKacWeight D q x w *
        ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) v
          ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) := by
    convert! hfirst w using 1
  have hsecond' (w) : fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D q y w)) x v z =
      feynmanKacWeight D q x w *
        (((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) v
            ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) v) *
          ((∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w) z
            ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w) z) +
          (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
            (x + brownianVectorEval u.val w) v z ∂occupationTimeMeasure q) +
          fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w) v z) := by
    convert! hsecond w using 1
  -- Dominated differentiation and continuous linear evaluation give the two formulas.
  refine ⟨fun y => (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y).2.2.2.1,
    he.symm ▸ hc, ?_, ?_, ?_, hv.congr (Filter.Eventually.of_forall hfirst'), ?_,
    hvz.congr (Filter.Eventually.of_forall hsecond'), ?_⟩
  · intro w
    convert! ((hp w).2.2 x v).1 using 1
  · intro w
    convert! ((hp w).2.2 x z).1 using 1
  · intro w
    convert! ((hs w).2 x v z).1 using 1
  · rw [he, hd x, ContinuousLinearMap.integral_apply (hint x).1 v]
    exact integral_congr_ae (Filter.Eventually.of_forall hfirst')
  · rw [he, hd' x, ContinuousLinearMap.integral_apply (hint x).2 v,
      ContinuousLinearMap.integral_apply hv' z]
    exact integral_congr_ae (Filter.Eventually.of_forall hsecond')

end PathLaws
