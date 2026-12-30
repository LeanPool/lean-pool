/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.SpatialDerivatives

/-!
# Joint continuity and domination of Feynman–Kac spatial jets

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The nested operator norm used in continuity estimates for the second derivative. -/
noncomputable local instance continuitySecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

/-- The real normed-space structure for the second derivative in the continuity argument. -/
noncomputable local instance continuitySecondDerivativeNormedSpace {E F : Type*} [NormedAddCommGroup
  E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

private theorem feynmanKacWeight_jet_continuity {ι : Type*} [Fintype ι]
    (D : SmoothFeynmanKacData ι) :
    Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      feynmanKacWeight D p.1 p.2.1 p.2.2) ∧
    Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      fderiv ℝ (fun y => feynmanKacWeight D p.1 y p.2.2) p.2.1) ∧
    Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D p.1 y p.2.2)) p.2.1) ∧
    ∀ q x w, let c :=
      (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) + D.derivativeBound
      ‖fderiv ℝ (fun y => feynmanKacWeight D q y w) x‖ ≤ feynmanKacWeight D q x w * c ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D q y w)) x‖ ≤
        feynmanKacWeight D q x w * (c + c * c) := by
  classical
  let W := fun q x w => feynmanKacWeight D q x w
  let A := fun q x w => (∫ u : Iic q, D.potential (x + brownianVectorEval u.val w)
    ∂occupationTimeMeasure q) + D.terminalLog (x + brownianVectorEval q w)
  let L := fun q x w => (∫ u : Iic q, fderiv ℝ D.potential (x + brownianVectorEval u.val w)
    ∂occupationTimeMeasure q) + fderiv ℝ D.terminalLog (x + brownianVectorEval q w)
  let M := fun q x w => (∫ u : Iic q, fderiv ℝ (fderiv ℝ D.potential)
    (x + brownianVectorEval u.val w) ∂occupationTimeMeasure q) +
      fderiv ℝ (fderiv ℝ D.terminalLog) (x + brownianVectorEval q w)
  have hV' : ContDiff ℝ 1 (fderiv ℝ D.potential) := D.potential_smooth.fderiv_right (by norm_num)
  have hG' : ContDiff ℝ 1 (fderiv ℝ D.terminalLog) := D.terminalLog_smooth.fderiv_right (by
    norm_num)
  have hdA (q x w) : HasFDerivAt (fun y => A q y w) (L q x w) x := by
    have ht := (FeynmanKacRegularityAux.hasFDerivAt_time_integral_translate D.potential
      (D.potential_smooth.of_le (by norm_num)) D.derivativeBound D.potential_fderiv_bound
      q (FeynmanKacRegularityAux.vectorPathOn q w) x).2.2
    have hg := (D.terminalLog_smooth.differentiable (by norm_num)
      (x + brownianVectorEval q w)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).add_const (brownianVectorEval q w))
    convert! ht.add hg using 1
  have hdL (q x w) : HasFDerivAt (fun y => L q y w) (M q x w) x := by
    have ht := (FeynmanKacRegularityAux.hasFDerivAt_time_integral_translate
      (fderiv ℝ D.potential) hV' D.derivativeBound D.potential_second_bound
      q (FeynmanKacRegularityAux.vectorPathOn q w) x).2.2
    have hg := (hG'.differentiable one_ne_zero (x + brownianVectorEval q w)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).add_const (brownianVectorEval q w))
    convert! ht.add hg using 1
  have hdW (q x w) : HasFDerivAt (fun y => W q y w) (W q x w • L q x w) x := by
    convert! (hdA q x w).exp using 1
  have heq (q w) : fderiv ℝ (fun y => W q y w) = fun y => W q y w • L q y w :=
    funext fun x => (hdW q x w).fderiv
  have heq2 (q x w) : fderiv ℝ (fderiv ℝ (fun y => W q y w)) x =
      W q x w • (M q x w + (L q x w).smulRight (L q x w)) := by
    rw [heq q w]
    convert! ((hdW q x w).smul (hdL q x w)).fderiv using 1
    ext v z
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_add]
    ring
  -- Running integrals remain continuous when their upper endpoint varies.
  let X := fun p : EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ)) =>
    (⟨fun u => p.1 + brownianVectorEval u p.2,
      continuous_const.add (continuous_vector_eval.comp (continuous_id.prodMk continuous_const))⟩ :
      C(ℝ≥0, EuclideanSpace ℝ ι))
  have hX : Continuous (fun p : (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) × ℝ≥0 => X p.1 p.2) :=
    continuous_fst.fst.add (continuous_vector_eval.comp (continuous_snd.prodMk continuous_fst.snd))
  have he : Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      p.2.1 + brownianVectorEval p.1 p.2.2) :=
    continuous_snd.fst.add (continuous_vector_eval.comp (continuous_fst.prodMk continuous_snd.snd))
  have hr0 : Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      ∫ u : Iic p.1, D.potential (p.2.1 + brownianVectorEval u.val p.2.2) ∂occupationTimeMeasure
          p.1)
        := by
    convert! FeynmanKacRegularityAux.continuous_time_integral D.potential D.potential.continuous X
      hX using 1
  have hcW : Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) => W p.1 p.2.1 p.2.2)
    :=
    Real.continuous_exp.comp (hr0.add (D.terminalLog.continuous.comp he))
  have hcL : Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) => L p.1 p.2.1 p.2.2)
    :=
    by
      have h := FeynmanKacRegularityAux.continuous_time_integral
        (fderiv ℝ D.potential) (D.potential_smooth.continuous_fderiv (by norm_num)) X hX
      convert! h.add ((D.terminalLog_smooth.continuous_fderiv (by norm_num)).comp he) using 1
  have hcM : Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) => M p.1 p.2.1 p.2.2)
    :=
    by
      have h := FeynmanKacRegularityAux.continuous_time_integral
        (fderiv ℝ (fderiv ℝ D.potential)) (hV'.continuous_fderiv one_ne_zero) X hX
      convert! h.add ((hG'.continuous_fderiv one_ne_zero).comp he) using 1
  refine ⟨hcW, ?_, ?_, ?_⟩
  · change Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      fderiv ℝ (fun y => W p.1 y p.2.2) p.2.1)
    simp only [heq]
    exact hcW.smul hcL
  · change Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      fderiv ℝ (fderiv ℝ (fun y => W p.1 y p.2.2)) p.2.1)
    simp only [heq2]
    exact hcW.smul (hcM.add
      (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ ι)
        (EuclideanSpace ℝ ι →L[ℝ] ℝ)).continuous.comp hcL).clm_apply hcL))
  · intro q x w
    dsimp only
    let c : ℝ := (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) +
      D.derivativeBound
    have hc : 0 ≤ c := add_nonneg (integral_nonneg fun _ => D.derivativeBound.val_nonneg)
        D.derivativeBound.val_nonneg
    have hLb : ‖L q x w‖ ≤ c := (norm_add_le _ _).trans (add_le_add
      (norm_integral_le_of_norm_le (integrable_const (D.derivativeBound : ℝ))
        (Filter.Eventually.of_forall fun _ => D.potential_fderiv_bound _))
          (D.terminalLog_fderiv_bound _))
    have hMb : ‖M q x w‖ ≤ c := (norm_add_le _ _).trans (add_le_add
      (norm_integral_le_of_norm_le (integrable_const (D.derivativeBound : ℝ))
        (Filter.Eventually.of_forall fun _ => D.potential_second_bound _))
          (D.terminalLog_second_bound _))
    have hp : 0 ≤ W q x w := Real.exp_nonneg _
    change ‖fderiv ℝ (fun y => W q y w) x‖ ≤ W q x w * c ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => W q y w)) x‖ ≤ W q x w * (c + c * c)
    constructor
    · rw [congrFun (heq q w) x, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left hLb hp
    · rw [heq2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hMb (by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul hLb hLb (norm_nonneg _) hc))) hp

private theorem feynmanKacWeight_local_domination {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ)
    (x : EuclideanSpace ℝ ι) :
    ∃ g : (ι → C(ℝ≥0, ℝ)) → ℝ, Integrable g μ ∧
      ∀ q : ℝ≥0, q ≤ T → ∀ y ∈ Metric.ball x 1, ∀ w,
        ‖feynmanKacWeight D q y w‖ +
          ‖fderiv ℝ (fun z => feynmanKacWeight D q z w) y‖ +
          ‖fderiv ℝ (fderiv ℝ (fun z => feynmanKacWeight D q z w)) y‖ ≤ g w := by
  -- Choose one exponential Brownian prefix envelope for the spatial unit ball.
  let b : ℝ := D.derivativeBound
  let c : ℝ := T * b + b
  let K : ℝ := 1 + 2 * c + c * c
  let A : ℝ := Real.exp (T * b + D.terminalLog x + b)
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖FeynmanKacRegularityAux.vectorPathOn T w‖
  have hb : 0 ≤ b := D.derivativeBound.val_nonneg
  have hc : 0 ≤ c := add_nonneg (mul_nonneg T.val_nonneg hb) hb
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hconst (q : ℝ≥0) :
      (∫ _u : Iic q, b ∂occupationTimeMeasure q) = q * b := by
    rw [integral_const, FeynmanKacRegularityAux.occupationTimeMeasure_real_univ, smul_eq_mul]
  refine ⟨fun w => (A * K) * Real.exp (b * R w),
    (FeynmanKacRegularityAux.exp_prefix_norm_integrable hB b hb).const_mul (A * K), ?_⟩
  intro q hq y hy w
  have hR : ‖brownianVectorEval q w‖ ≤ R w :=
    (FeynmanKacRegularityAux.vectorPathOn T w).norm_coe_le_norm ⟨q, hq⟩
  have hdist : ‖y - x‖ ≤ 1 := (Metric.mem_ball.mp hy).le
  -- The terminal derivative bound controls translated terminal values.
  have hG := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => D.terminalLog_smooth.differentiable (by norm_num) z)
    (fun z _ => D.terminalLog_fderiv_bound z)
    (convex_univ : Convex ℝ (univ : Set (EuclideanSpace ℝ ι)))
    (mem_univ x) (mem_univ (y + brownianVectorEval q w))
  have hnorm : ‖y + brownianVectorEval q w - x‖ ≤ 1 + R w := by
    calc
      _ = ‖(y - x) + brownianVectorEval q w‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖brownianVectorEval q w‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hdist hR
  have hlog : D.terminalLog (y + brownianVectorEval q w) ≤
      D.terminalLog x + b * (1 + R w) := by
    have h := (le_abs_self _).trans (hG.trans (mul_le_mul_of_nonneg_left hnorm hb))
    linarith only [h]
  have hrun : (∫ u : Iic q, D.potential (y + brownianVectorEval u.val w)
      ∂occupationTimeMeasure q) ≤ T * b := by
    calc
      _ ≤ ∫ _u : Iic q, b ∂occupationTimeMeasure q := integral_mono
        (feynmanKac_time_integrable_provider D q y w) (integrable_const b)
        (fun _ => (le_abs_self _).trans (D.potential_bound _))
      _ = q * b := hconst q
      _ ≤ T * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hb
  have hW : feynmanKacWeight D q y w ≤ A * Real.exp (b * R w) := by
    rw [show A = Real.exp (T * b + D.terminalLog x + b) from rfl, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith only [hrun, hlog]
  -- The same envelope bounds both spatial derivative orders.
  let cq : ℝ := (∫ _u : Iic q, b ∂occupationTimeMeasure q) + b
  have hcq : 0 ≤ cq := add_nonneg (integral_nonneg fun _ => hb) hb
  have hcqc : cq ≤ c := by
    dsimp only [cq, c]
    rw [hconst]
    exact add_le_add_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hq) hb) b
  have hquad : cq + cq * cq ≤ c + c * c :=
    add_le_add hcqc (mul_le_mul hcqc hcqc hcq hc)
  have hj := (feynmanKacWeight_jet_continuity D).2.2.2 q y w
  have hp : 0 ≤ feynmanKacWeight D q y w := Real.exp_nonneg _
  calc
    _ ≤ feynmanKacWeight D q y w + feynmanKacWeight D q y w * c +
        feynmanKacWeight D q y w * (c + c * c) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact add_le_add (add_le_add_right
        (hj.1.trans (mul_le_mul_of_nonneg_left hcqc hp)) _)
        (hj.2.trans (mul_le_mul_of_nonneg_left hquad hp))
    _ = feynmanKacWeight D q y w * K := by dsimp only [K]; ring
    _ ≤ (A * Real.exp (b * R w)) * K := mul_le_mul_of_nonneg_right hW hK
    _ = (A * K) * Real.exp (b * R w) := by ring

namespace FeynmanKacRegularityInternal

/-- Brownian averaging preserves joint continuity of all three spatial jets; [BI-4.5]. -/
theorem feynmanKac_jet_continuity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ) :
    Continuous (fun p : Iic T × EuclideanSpace ℝ ι => (feynmanKac μ D p.1.val p.2).toReal) ∧
    Continuous (fun p : Iic T × EuclideanSpace ℝ ι =>
      fderiv ℝ (fun y => (feynmanKac μ D p.1.val y).toReal) p.2) ∧
    Continuous (fun p : Iic T × EuclideanSpace ℝ ι =>
      fderiv ℝ (fderiv ℝ (fun y => (feynmanKac μ D p.1.val y).toReal)) p.2) := by
  -- Combine pathwise continuity with the local integrable envelope.
  obtain ⟨hc0, hc1, hc2, _⟩ := feynmanKacWeight_jet_continuity D
  have hm (p : Iic T × EuclideanSpace ℝ ι) :
      Continuous (fun w : ι → C(ℝ≥0, ℝ) => (p.1.val, (p.2, w))) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hp (w : ι → C(ℝ≥0, ℝ)) :
      Continuous (fun p : Iic T × EuclideanSpace ℝ ι => (p.1.val, (p.2, w))) :=
    continuous_fst.subtypeVal.prodMk (continuous_snd.prodMk continuous_const)
  have hdom := feynmanKacWeight_local_domination D hB
  have h0 : Continuous (fun p : Iic T × EuclideanSpace ℝ ι =>
      ∫ w, feynmanKacWeight D p.1.val p.2 w ∂μ) := by
    apply FeynmanKacRegularityAux.continuous_integral_of_spatial_local_domination μ _
      (fun p => (hc0.comp (hm p)).aestronglyMeasurable) (fun w => hc0.comp (hp w))
    intro x
    obtain ⟨g, hg, hb⟩ := hdom x
    refine ⟨g, hg, fun a y hy w => ?_⟩
    have h := hb a.val a.property y hy w
    change ‖feynmanKacWeight D a.val y w‖ ≤ g w
    linarith only [h, norm_nonneg (fderiv ℝ (fun z => feynmanKacWeight D a.val z w) y),
      norm_nonneg (fderiv ℝ (fderiv ℝ (fun z => feynmanKacWeight D a.val z w)) y)]
  have h1 : Continuous (fun p : Iic T × EuclideanSpace ℝ ι =>
      ∫ w, fderiv ℝ (fun y => feynmanKacWeight D p.1.val y w) p.2 ∂μ) := by
    apply FeynmanKacRegularityAux.continuous_integral_of_spatial_local_domination μ _
      (fun p => (hc1.comp (hm p)).aestronglyMeasurable) (fun w => hc1.comp (hp w))
    intro x
    obtain ⟨g, hg, hb⟩ := hdom x
    refine ⟨g, hg, fun a y hy w => ?_⟩
    have h := hb a.val a.property y hy w
    change ‖fderiv ℝ (fun z => feynmanKacWeight D a.val z w) y‖ ≤ g w
    linarith only [h, norm_nonneg (feynmanKacWeight D a.val y w),
      norm_nonneg (fderiv ℝ (fderiv ℝ (fun z => feynmanKacWeight D a.val z w)) y)]
  have h2 : Continuous (fun p : Iic T × EuclideanSpace ℝ ι =>
      ∫ w, fderiv ℝ (fderiv ℝ (fun y => feynmanKacWeight D p.1.val y w)) p.2 ∂μ) := by
    apply FeynmanKacRegularityAux.continuous_integral_of_spatial_local_domination μ _
      (fun p => (hc2.comp (hm p)).aestronglyMeasurable) (fun w => hc2.comp (hp w))
    intro x
    obtain ⟨g, hg, hb⟩ := hdom x
    refine ⟨g, hg, fun a y hy w => ?_⟩
    have h := hb a.val a.property y hy w
    change ‖fderiv ℝ (fderiv ℝ (fun z => feynmanKacWeight D a.val z w)) y‖ ≤ g w
    linarith only [h, norm_nonneg (feynmanKacWeight D a.val y w),
      norm_nonneg (fderiv ℝ (fun z => feynmanKacWeight D a.val z w) y)]
  -- Identify the integrated pathwise jets with the expectation derivatives.
  have he (q : Iic T) : (fun y => (feynmanKac μ D q.val y).toReal) =
      fun y => ∫ w, feynmanKacWeight D q.val y w ∂μ :=
    funext fun y => (feynmanKac_integrable_pos_provider μ ℱ T D hB q.val q.property y).2.2.2.2
  refine ⟨h0.congr (fun p => (congrFun (he p.1) p.2).symm), ?_, ?_⟩
  · apply h1.congr
    intro p
    rw [he p.1]
    exact ((feynmanKac_integral_derivatives D hB p.1.val p.1.property).2.2.1 p.2).symm
  · apply h2.congr
    intro p
    rw [he p.1]
    exact ((feynmanKac_integral_derivatives D hB p.1.val p.1.property).2.2.2.1 p.2).symm

end FeynmanKacRegularityInternal

end PathLaws
