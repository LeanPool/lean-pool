/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.BrownianAveraging

/-!
# Spatial and potential-weighted Itô expectations

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Cache the nested operator norm in the spatial Itô calculation. -/
noncomputable local instance spatialItoSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- Taking expectations in spatial Itô removes the square-integrable Brownian
integrals. The time drift and stochastic square integrability are explicit;
this is the heat-increment step in [BI-4.5]. -/
theorem brownian_spatial_ito_expectation {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (f : EuclideanSpace ℝ ι → ℝ)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ ι)
    (hsq : ∀ i, Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
      (fderiv ℝ f (x + B ⟨z.1, hz⟩ z.2) (EuclideanSpace.single i 1)) ^ 2 else 0)
      (timeProbabilityMeasure T P))
    (hgen : Integrable (fun p : Iic T × Ω => (1 / 2 : ℝ) * ∑ i,
      fderiv ℝ (fderiv ℝ f) (x + B p.1 p.2)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      ((occupationTimeMeasure T).prod P)) :
    Integrable (fun ω => f (x + B ⟨T, le_rfl⟩ ω)) P ∧
    (∫ ω, f (x + B ⟨T, le_rfl⟩ ω) ∂P) - f x =
      ∫ u : Iic T, (∫ ω, (1 / 2 : ℝ) * ∑ i,
        fderiv ℝ (fderiv ℝ f) (x + B u ω)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ∂P)
        ∂occupationTimeMeasure T := by
  classical
  let := hB.probability
  -- Apply spatial Itô to the translated Brownian path.
  let F := C12Function.ofSpatial T f hf
  let D := fun (u : Iic T) (ω : Ω) => (1 / 2 : ℝ) * ∑ i,
    fderiv ℝ (fderiv ℝ f) (x + B u ω)
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
  have hvzero : eVariationOn (fun _ : Iic T => x) univ = 0 :=
    eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  have hvar : BoundedVariationOn (fun _ : Iic T => x) univ := by
    change eVariationOn (fun _ : Iic T => x) univ ≠ ∞
    rw [hvzero]
    exact ENNReal.zero_ne_top
  have hA : IsContinuousFiniteVariationProcess (fun (_ : Iic T) (_ : Ω) => x) P :=
    ⟨fun _ => measurable_const, Filter.Eventually.of_forall fun _ => continuous_const,
      Filter.Eventually.of_forall fun _ => hvar⟩
  obtain ⟨I, hI, hformula⟩ := ito_formula_provider hB (fun _ _ => x) hA
    (fun _ => measurable_const) F
  have hgrad (u : Iic T) (ω : Ω) (i : ι) :
      F.gradient u (B u ω + x) (EuclideanSpace.single i 1) =
        fderiv ℝ f (x + B u ω) (EuclideanSpace.single i 1) := by
    simp only [F, C12Function.gradient, C12Function.ofSpatial, add_comm]
  have hgenerator (u : Iic T) (ω : Ω) : F.generator 1 u (B u ω + x) = D u ω := by
    simp only [F, C12Function.generator, C12Function.ofSpatial, spatialHessian,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, zero_add, add_comm, D]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hm (i : ι) (u : Iic T) :
      Measurable[ℱ u.val] (fun ω => F.gradient u (B u ω + x) (EuclideanSpace.single i 1)) := by
    simp only [hgrad]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).measurable.comp
      ((hf.continuous_fderiv (by norm_num)).measurable.comp
        (measurable_const.add (hB.adapted u)))
  have hc (i : ι) : ∀ᵐ ω ∂P,
      Continuous (fun u : Iic T => F.gradient u (B u ω + x) (EuclideanSpace.single i 1)) := by
    filter_upwards [hB.continuous] with ω hω
    simp only [hgrad]
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      ((hf.continuous_fderiv (by norm_num)).comp (continuous_const.add hω))
  have hsq' (i : ι) : Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
      (F.gradient ⟨z.1, hz⟩ (B ⟨z.1, hz⟩ z.2 + x) (EuclideanSpace.single i 1)) ^ 2 else 0)
      (timeProbabilityMeasure T P) := by simpa only [hgrad] using hsq i
  -- Square integrability gives true stochastic integrals with zero mean.
  choose J hJinput hJtrue hJmem using fun i =>
    (hI i).of_integrable_sq_provider (hm i) (hc i) (hsq' i)
  have hzero (i : ι) : ∀ᵐ ω ∂P, I i ⟨0, T.val_nonneg⟩ ω = 0 :=
    (hJtrue i).memLp_and_zero_provider.2
  have hmean (i : ι) : (∫ ω, I i ⟨T, le_rfl⟩ ω ∂P) = 0 :=
    (integral_congr_ae ((hJtrue i).2.2 ⟨T, le_rfl⟩)).trans
      (integral_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ (J i)).2
  have hintI : Integrable (fun ω => ∑ i, I i ⟨T, le_rfl⟩ ω) P :=
    integrable_finsetSum Finset.univ fun i _ => (hJmem i ⟨T, le_rfl⟩).integrable one_le_two
  have hintD : Integrable (fun ω => ∫ u, D u ω ∂occupationTimeMeasure T) P :=
    hgen.integral_prod_right
  have htime : Ioc (⟨0, T.val_nonneg⟩ : Iic T) ⟨T, le_rfl⟩ =ᵐ[occupationTimeMeasure T] univ := by
    filter_upwards [(occupationTimeMeasure T).ae_ne (⟨0, T.val_nonneg⟩ : Iic T)] with u hu
    exact ⟨fun _ => mem_univ _, fun _ =>
      ⟨lt_of_le_of_ne (show (⟨0, T.val_nonneg⟩ : Iic T) ≤ u from u.val.val_nonneg) hu.symm,
          u.property⟩⟩
  -- Integrate the pathwise identity and remove the stochastic terms.
  have hpath : (fun ω => f (x + B ⟨T, le_rfl⟩ ω) - f x) =ᵐ[P]
      (fun ω => (∑ i, I i ⟨T, le_rfl⟩ ω) + ∫ u, D u ω ∂occupationTimeMeasure T) := by
    filter_upwards [hformula, hB.zero, ae_all_iff.2 hzero] with ω hω hB0 hI0
    obtain ⟨hv, _, _, he⟩ := hω
    have hν : hv.vectorMeasure.variation univ = 0 :=
      le_antisymm (hv.variation_vectorMeasure_univ_le.trans_eq hvzero) bot_le
    have hz := VectorMeasure.setIntegral_of_variation_apply_eq_zero
      (B := (ContinuousLinearMap.apply ℝ ℝ).flip)
      (s := Ioc (⟨0, T.val_nonneg⟩ : Iic T) ⟨T, le_rfl⟩)
      (fun u => F.gradient u (B u ω + x)) (measure_mono_null (subset_univ _) hν)
    have ht := he ⟨0, T.val_nonneg⟩ ⟨T, le_rfl⟩ (show (0 : ℝ≥0) ≤ T from T.val_nonneg)
    rw [hz, add_zero, Measure.restrict_congr_set htime, Measure.restrict_univ] at ht
    simp only [hgenerator] at ht
    simpa only [F, C12Function.ofSpatial, hB0, zero_add, add_zero, add_comm,
      hI0, sub_zero] using ht
  have hend : Integrable (fun ω => f (x + B ⟨T, le_rfl⟩ ω)) P := by
    have he : (fun ω => (∑ i, I i ⟨T, le_rfl⟩ ω) +
        (∫ u, D u ω ∂occupationTimeMeasure T) + f x) =ᵐ[P]
        (fun ω => f (x + B ⟨T, le_rfl⟩ ω)) := by
      filter_upwards [hpath] with ω hω
      linarith only [hω]
    exact ((hintI.add hintD).add (integrable_const (f x))).congr he
  refine ⟨hend, ?_⟩
  calc
    _ = ∫ ω, (f (x + B ⟨T, le_rfl⟩ ω) - f x) ∂P := by
      rw [integral_sub hend (integrable_const (f x)), integral_const, probReal_univ, one_smul]
    _ = ∫ ω, (∑ i, I i ⟨T, le_rfl⟩ ω) + (∫ u, D u ω ∂occupationTimeMeasure T) ∂P :=
      integral_congr_ae hpath
    _ = ∫ ω, (∫ u, D u ω ∂occupationTimeMeasure T) ∂P := by
      rw [integral_add hintI hintD, integral_finsetSum _ fun i _ =>
        (hJmem i ⟨T, le_rfl⟩).integrable one_le_two]
      simp only [hmean, Finset.sum_const_zero, zero_add]
    _ = _ := (integral_integral_swap hgen).symm

/-- Exponential bounds on the first two derivatives justify the expectation
form of spatial Itô for a translated Brownian path, as required in [BI-4.5]. -/
theorem brownian_spatial_ito_of_exp_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 2 f)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : ∀ z, ‖fderiv ℝ f z‖ + ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C * Real.exp (a * ‖z‖))
    (x : EuclideanSpace ℝ ι) (s : ℝ≥0) (hs : s ≤ T) :
    Integrable (fun w => f (x + brownianVectorEval s w)) P ∧
    (∫ w, f (x + brownianVectorEval s w) ∂P) - f x =
      ∫ u : Iic s, (∫ w, (1 / 2 : ℝ) * ∑ i,
        fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u.val w)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ∂P)
        ∂occupationTimeMeasure s := by
  let := hB.probability
  -- A Brownian prefix envelope controls both derivative orders.
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖vectorPathOn T w‖
  let L := fun w => (C * Real.exp (a * ‖x‖)) * Real.exp (a * R w)
  have hLi : Integrable L P := (exp_prefix_norm_integrable hB a ha).const_mul _
  have hLsq : Integrable (fun w => L w ^ 2) P := by
    have he (w) : L w ^ 2 = (C * Real.exp (a * ‖x‖)) ^ 2 * Real.exp ((2 * a) * R w) := by
      dsimp only [L]
      rw [mul_pow]
      have hexp : Real.exp ((2 * a) * R w) = Real.exp (a * R w) ^ 2 := by
        rw [mul_assoc]
        exact Real.exp_natCast_mul 2 (a * R w)
      rw [hexp]
    simp_rw [he]
    exact (exp_prefix_norm_integrable hB (2 * a) (mul_nonneg (by norm_num) ha)).const_mul _
  have hL (u : ℝ≥0) (hu : u ≤ T) (w) :
      ‖fderiv ℝ f (x + brownianVectorEval u w)‖ +
        ‖fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u w)‖ ≤ L w := by
    have hn := (norm_add_le x (brownianVectorEval u w)).trans
      (add_le_add_right ((vectorPathOn T w).norm_coe_le_norm ⟨u, hu⟩) ‖x‖)
    calc
      _ ≤ C * Real.exp (a * ‖x + brownianVectorEval u w‖) := hb _
      _ ≤ C * Real.exp (a * (‖x‖ + R w)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)) hC
      _ = L w := by dsimp only [L]; rw [mul_add, Real.exp_add, mul_assoc]
  have he (i : ι) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hgrad (u : ℝ≥0) (hu : u ≤ T) (w) (i : ι) :
      ‖fderiv ℝ f (x + brownianVectorEval u w) (EuclideanSpace.single i 1)‖ ≤ L w := by
    calc
      _ ≤ ‖fderiv ℝ f (x + brownianVectorEval u w)‖ * ‖EuclideanSpace.single i 1‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ f (x + brownianVectorEval u w)‖ := by rw [he, mul_one]
      _ ≤ L w := (le_add_of_nonneg_right (norm_nonneg _)).trans (hL u hu w)
  have hhess (u : ℝ≥0) (hu : u ≤ T) (w) (i : ι) :
      ‖fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u w)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤ L w := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u w)‖ *
          ‖EuclideanSpace.single i (1 : ℝ)‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u w)‖ := by rw [he, mul_one, mul_one]
      _ ≤ L w := (le_add_of_nonneg_left (norm_nonneg _)).trans (hL u hu w)
  have hvec : Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => brownianVectorEval p.1 p.2) :=
    continuous_brownianVectorEval
  -- Verify stochastic square integrability and integrability of the drift.
  have hsq (i : ι) : Integrable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) =>
      if z.1 ≤ s then (fderiv ℝ f (x + brownianVectorEval z.1 z.2)
        (EuclideanSpace.single i 1)) ^ 2 else 0) (timeProbabilityMeasure s P) := by
    have hm : Measurable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) =>
        if z.1 ≤ s then (fderiv ℝ f (x + brownianVectorEval z.1 z.2)
          (EuclideanSpace.single i 1)) ^ 2 else 0) := by
      apply Measurable.ite (measurableSet_le measurable_fst measurable_const) _ measurable_const
      exact (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        ((hf.continuous_fderiv (by norm_num)).comp (continuous_const.add
          hvec))).measurable).pow_const 2
    apply (hLsq.comp_snd (Measure.map Real.toNNReal (volume.restrict (Icc 0 (s : ℝ))))).mono'
      hm.aestronglyMeasurable
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc s P] with z hz
    rw [ite_eq_left hz.2, Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by dsimp only [L]; positivity)).mpr
      (by simpa only [Real.norm_eq_abs] using hgrad z.1 (hz.2.trans hs) z.2 i)
  have hgen : Integrable (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) =>
      (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval p.1.val p.2)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) ((occupationTimeMeasure s).prod P)
          := by
    have hv : Continuous (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) => x + brownianVectorEval p.1.val p.2) :=
      continuous_const.add (hvec.comp (continuous_fst.subtypeVal.prodMk continuous_snd))
    have hm : Continuous (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) =>
        (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval p.1.val p.2)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) := by
      apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      exact (((hf.fderiv_right (by norm_num)).continuous_fderiv one_ne_zero).comp hv).clm_apply
        continuous_const |>.clm_apply continuous_const
    apply ((hLi.const_mul ((1 / 2 : ℝ) * Fintype.card ι)).comp_snd (occupationTimeMeasure s)).mono'
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) * ∑ i, ‖fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval p.1.val p.2)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ∑ _i : ι, L p.2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ => hhess p.1.val (p.1.property.trans hs) p.2 i) (by norm_num)
      _ = ((1 / 2 : ℝ) * Fintype.card ι) * L p.2 := by simp [mul_assoc]
  exact brownian_spatial_ito_expectation (hB.restrict_provider hs) f hf x hsq hgen

/-- The Euclidean trace of a bilinear form is bounded by the dimension times
its operator norm. This controls the spatial Itô drift in [BI-4.5]. -/
theorem norm_euclidean_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) :
    ‖∑ i, L (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ ≤
      (Fintype.card ι : ℝ) * ‖L‖ := by
  calc
    _ ≤ ∑ i, ‖L (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, ‖L‖ := Finset.sum_le_sum fun i _ => by
      have h := (ContinuousLinearMap.le_opNorm (L (EuclideanSpace.single i 1))
        (EuclideanSpace.single i 1)).trans (mul_le_mul_of_nonneg_right
          (ContinuousLinearMap.le_opNorm L (EuclideanSpace.single i 1)) (norm_nonneg _))
      simpa only [PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one] using h
    _ = _ := by simp

end PathLaws.FeynmanKacRegularityAux

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Itô's formula with the exponential of an accumulated potential. The drift
is the weighted heat-plus-potential generator, with local integrals in the
original Brownian coordinates and explicit time integrability; [BI-4.5]. -/
theorem ito_integrating_factor {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {P : Measure Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (F : C12Function ι T)
    (V : Ω → C(Iic T, ℝ)) (hV : ∀ u, Measurable[ℱ u.val] (fun w => V w u)) :
    let C := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
    (∀ w, Integrable (V w) (occupationTimeMeasure T)) ∧
    ∃ I : ι → Iic T → Ω → ℝ,
      (∀ i, IsLocalBrownianIntegral hB i (fun u w =>
        Real.exp (C u w) * F.gradient u (B u w) (EuclideanSpace.single i 1)) (I i)) ∧
      ∀ᵐ w ∂P,
        Integrable (fun u => Real.exp (C u w) *
          (F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w)))
          (occupationTimeMeasure T) ∧
        ∀ s t : Iic T, s ≤ t →
          Real.exp (C t w) * F.toFun (t.val : ℝ) (B t w) -
            Real.exp (C s w) * F.toFun (s.val : ℝ) (B s w) =
          (∑ i, (I i t w - I i s w)) +
            ∫ u in Ioc s t, Real.exp (C u w) *
              (F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w))
              ∂occupationTimeMeasure T := by
  classical
  let C := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
  let e := EuclideanSpace.single (none : Option ι) (1 : ℝ)
  let W : Ω → C(Iic T, EuclideanSpace ℝ (Option ι)) :=
    fun w => ⟨fun u => V w u • e, (V w).continuous.smul continuous_const⟩
  have hW (u) : Measurable[ℱ u.val] (fun w => W w u) := (hV u).smul_const e
  let A := fun u w => ∫ v in Iic u, W w v ∂occupationTimeMeasure T
  let B' := fun u w => WithLp.toLp 2 (fun j : Option ι => j.elim 0 (fun i => B u w i))
  let X := fun u w => B' u w + A u w
  let G := F.withPotentialCoordinate
  have hB' := hB.withPotentialCoordinate
  have hA := integratedPotential_finiteVariation (P := P) W hW
  have hAa (u) : Measurable[ℱ u.val] (A u) :=
    measurable_time_integral_of_continuous_adapted W hW u
  have hAval (u : Iic T) (w : Ω) : A u w = C u w • e := integral_smul_const _ e
  have hproj (u : Iic T) (w : Ω) : brownianPotentialProjection (X u w) = B u w := by
    rw [show X u w = B' u w + A u w from rfl, map_add, hAval, map_smul,
      brownianPotentialProjection_single_none, smul_zero, add_zero]
    ext i
    rfl
  have hnone (u : Iic T) (w : Ω) : X u w none = C u w := by
    rw [show X u w = B' u w + A u w from rfl, hAval]
    simp only [PiLp.add_apply, PiLp.smul_apply, e, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one]
    exact zero_add _
  have hgrad (i : ι) (u : Iic T) (w : Ω) :
      G.gradient u (X u w) (EuclideanSpace.single (some i) 1) =
        Real.exp (C u w) * F.gradient u (B u w) (EuclideanSpace.single i 1) := by
    rw [C12Function.withPotentialCoordinate_gradient_some, hproj, hnone]
  have hval (u : Iic T) (w : Ω) : G.toFun (u.val : ℝ) (X u w) =
      Real.exp (C u w) * F.toFun (u.val : ℝ) (B u w) := by
    rw [C12Function.withPotentialCoordinate_apply, hproj, hnone, mul_comm]
  have hgen (u : Iic T) (w : Ω) :
      G.generator (brownianPotentialEmbeddingMatrix * (1 : Matrix ι ι ℝ) *
        brownianPotentialEmbeddingMatrix.transpose) u (X u w) =
      Real.exp (C u w) * F.generator 1 u (B u w) := by
    rw [C12Function.withPotentialCoordinate_generator, hproj, hnone, mul_comm]
  have hfv (u : Iic T) (w : Ω) : G.gradient u (X u w) (W w u) =
      Real.exp (C u w) * (V w u * F.toFun (u.val : ℝ) (B u w)) := by
    change G.gradient u (X u w) (V w u • e) = _
    rw [map_smul]
    change V w u * G.gradient u (X u w) (EuclideanSpace.single none 1) = _
    rw [C12Function.withPotentialCoordinate_gradient_none, hval]
    ring
  -- Adjoin the finite-variation potential coordinate and apply Itô once.
  obtain ⟨J, hJ, hformula⟩ := ito_formula_provider hB' A hA hAa G
  have hJ0 : ∀ᵐ w ∂P, ∀ u, J none u w = 0 :=
    (hJ none).eq_zero_of_covariance_zero
      (brownianPotentialEmbeddingMatrix_covariance (1 : Matrix ι ι ℝ) none none)
  have hI (i : ι) : IsLocalBrownianIntegral hB i (fun u w =>
      Real.exp (C u w) * F.gradient u (B u w) (EuclideanSpace.single i 1)) (J (some i)) := by
    have hc := IsLocalBrownianIntegral.coordinate_congr (hB := hB') (i := some i)
      hB i (fun _ _ => rfl) (hJ (some i))
    change IsLocalBrownianIntegral hB i
      (fun u w => G.gradient u (X u w) (EuclideanSpace.single (some i) 1)) (J (some i)) at hc
    simpa only [hgrad] using hc
  refine ⟨fun w => (V w).continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), fun i => J (some i), hI, ?_⟩
  -- Convert the Stieltjes integral to time integration and combine both drifts.
  filter_upwards [hformula, hJ0, hB'.continuous, hA.2.1] with w hw hz hb ha
  obtain ⟨hv, _, _, he⟩ := hw
  have hxc : Continuous (fun u => X u w) := hb.add ha
  have hl := G.continuous_gradient.comp (continuous_id.prodMk hxc)
  have hcgen := (G.continuous_generator (brownianPotentialEmbeddingMatrix *
    (1 : Matrix ι ι ℝ) * brownianPotentialEmbeddingMatrix.transpose)).comp
      (continuous_id.prodMk hxc)
  have hiFV : Integrable (fun u => G.gradient u (X u w) (W w u))
      (occupationTimeMeasure T) := (hl.clm_apply (W w).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hiGen : Integrable (fun u => G.generator (brownianPotentialEmbeddingMatrix *
      (1 : Matrix ι ι ℝ) * brownianPotentialEmbeddingMatrix.transpose) u (X u w))
      (occupationTimeMeasure T) := hcgen.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hsum (u : Iic T) : G.gradient u (X u w) (W w u) +
      G.generator (brownianPotentialEmbeddingMatrix * (1 : Matrix ι ι ℝ) *
        brownianPotentialEmbeddingMatrix.transpose) u (X u w) = Real.exp (C u w) *
        (F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w)) := by
    rw [hfv, hgen]
    ring
  refine ⟨(hiFV.add hiGen).congr (Filter.Eventually.of_forall hsum), ?_⟩
  intro s t hst
  have hs := stieltjes_time_cumulative_on (W w)
    ((W w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hv (fun u => G.gradient u (X u w)) hl (Ioc s t) measurableSet_Ioc
  have hh := he s t hst
  rw [hs] at hh
  change G.toFun (t.val : ℝ) (X t w) - G.toFun (s.val : ℝ) (X s w) =
    (∑ i, (J i t w - J i s w)) +
      (∫ u in Ioc s t, G.gradient u (X u w) (W w u) ∂occupationTimeMeasure T) +
      ∫ u in Ioc s t, G.generator (brownianPotentialEmbeddingMatrix *
        (1 : Matrix ι ι ℝ) * brownianPotentialEmbeddingMatrix.transpose) u (X u w)
        ∂occupationTimeMeasure T at hh
  rw [add_assoc, ← integral_add hiFV.integrableOn hiGen.integrableOn] at hh
  simp only [Fintype.sum_option, hz, sub_self, zero_add, hval, hsum] at hh
  exact hh

end PathLaws

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Square-integrable weighted gradients remove the stochastic terms from the
potential-weighted Itô identity. The drift integrability permits Fubini, giving
the expectation of its time integral, as used in [BI-4.5]. -/
theorem ito_integrating_factor_expectation {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {P : Measure Ω} {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (F : C12Function ι T)
    (V : Ω → C(Iic T, ℝ)) (hV : ∀ u, Measurable[ℱ u.val] (fun w => V w u))
    (hsq : ∀ i, Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
      (Real.exp (∫ v in Iic (⟨z.1, hz⟩ : Iic T), V z.2 v ∂occupationTimeMeasure T) *
        F.gradient ⟨z.1, hz⟩ (B ⟨z.1, hz⟩ z.2) (EuclideanSpace.single i 1)) ^ 2 else 0)
      (timeProbabilityMeasure T P))
    (hgen : Integrable (fun p : Iic T × Ω =>
      Real.exp (∫ v in Iic p.1, V p.2 v ∂occupationTimeMeasure T) *
        (F.generator 1 p.1 (B p.1 p.2) + V p.2 p.1 * F.toFun (p.1.val : ℝ) (B p.1 p.2)))
      ((occupationTimeMeasure T).prod P)) :
    let C := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
    (∀ w, Integrable (V w) (occupationTimeMeasure T)) ∧
    Integrable (fun w => Real.exp (C ⟨T, le_rfl⟩ w) * F.toFun T (B ⟨T, le_rfl⟩ w)) P ∧
    Integrable (fun u => ∫ w, Real.exp (C u w) *
      (F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w)) ∂P)
      (occupationTimeMeasure T) ∧
    (∫ w, Real.exp (C ⟨T, le_rfl⟩ w) * F.toFun T (B ⟨T, le_rfl⟩ w) ∂P) -
        F.toFun 0 0 =
      ∫ u : Iic T, (∫ w, Real.exp (C u w) *
        (F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w)) ∂P)
        ∂occupationTimeMeasure T := by
  classical
  let := hB.probability
  let C := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
  let D := fun u w => Real.exp (C u w) *
    (F.generator 1 u (B u w) + V w u * F.toFun (u.val : ℝ) (B u w))
  obtain ⟨hVin, I, hI, hformula⟩ := ito_integrating_factor hB F V hV
  have hgrad (i : ι) : Continuous (fun p : Iic T × EuclideanSpace ℝ ι =>
      F.gradient p.1 p.2 (EuclideanSpace.single i 1)) :=
    F.continuous_gradient.clm_apply continuous_const
  have hm (i : ι) (u : Iic T) : Measurable[ℱ u.val] (fun w =>
      Real.exp (C u w) * F.gradient u (B u w) (EuclideanSpace.single i 1)) :=
    (measurable_time_integral_of_continuous_adapted V hV u).exp.mul
      ((hgrad i).measurable.comp (measurable_const.prodMk (hB.adapted u)))
  have hc (i : ι) : ∀ᵐ w ∂P, Continuous (fun u =>
      Real.exp (C u w) * F.gradient u (B u w) (EuclideanSpace.single i 1)) := by
    filter_upwards [hB.continuous] with w hw
    exact (continuous_time_cumulative_of_integrable (V w) (hVin w)).rexp.mul
      ((hgrad i).comp (continuous_id.prodMk hw))
  -- The exponential gradient envelope makes each local integral a true L² integral.
  choose J _ hJ hJmem using fun i => (hI i).of_integrable_sq_provider (hm i) (hc i) (hsq i)
  have hzero (i : ι) := (hJ i).memLp_and_zero_provider.2
  have hmean (i : ι) : (∫ w, I i ⟨T, le_rfl⟩ w ∂P) = 0 :=
    (integral_congr_ae ((hJ i).2.2 ⟨T, le_rfl⟩)).trans
      (integral_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ (J i)).2
  have hiI := integrable_finsetSum Finset.univ fun i _ =>
    (hJmem i ⟨T, le_rfl⟩).integrable one_le_two
  have hiD : Integrable (fun w => ∫ u, D u w ∂occupationTimeMeasure T) P := hgen.integral_prod_right
  have htime : Ioc (⟨0, T.val_nonneg⟩ : Iic T) ⟨T, le_rfl⟩ =ᵐ[occupationTimeMeasure T] univ := by
    filter_upwards [(occupationTimeMeasure T).ae_ne (⟨0, T.val_nonneg⟩ : Iic T)] with u hu
    exact ⟨fun _ => mem_univ _, fun _ =>
      ⟨lt_of_le_of_ne (show (⟨0, T.val_nonneg⟩ : Iic T) ≤ u from u.val.val_nonneg) hu.symm,
          u.property⟩⟩
  have hC0 (w : Ω) : C ⟨0, T.val_nonneg⟩ w = 0 := by
    have he := (time_integral_restrictHorizon (⟨0,
        T.val_nonneg⟩ : Iic T) (V w) (V w).continuous).2.2
    simpa only [OccupationExponential.occupationTimeMeasure_zero, integral_zero_measure] using
      he.symm
  have heq : (fun w => Real.exp (C ⟨T, le_rfl⟩ w) * F.toFun T (B ⟨T, le_rfl⟩ w) - F.toFun 0 0) =ᵐ[P]
      (fun w => (∑ i, I i ⟨T, le_rfl⟩ w) + ∫ u, D u w ∂occupationTimeMeasure T) := by
    filter_upwards [hformula, hB.zero, ae_all_iff.mpr hzero] with w hw hb hz
    have he := hw.2 ⟨0, T.val_nonneg⟩ ⟨T, le_rfl⟩ T.val_nonneg
    rw [Measure.restrict_congr_set htime, Measure.restrict_univ] at he
    change Real.exp (C ⟨T, le_rfl⟩ w) * F.toFun T (B ⟨T, le_rfl⟩ w) -
      Real.exp (C ⟨0, T.val_nonneg⟩ w) * F.toFun (0 : ℝ≥0) (B ⟨0, T.val_nonneg⟩ w) =
      (∑ i, (I i ⟨T, le_rfl⟩ w - I i ⟨0, T.val_nonneg⟩ w)) +
        ∫ u, D u w ∂occupationTimeMeasure T at he
    simpa only [hC0, Real.exp_zero, one_mul, hb, hz, sub_zero, NNReal.coe_zero] using he
  have hiEnd : Integrable (fun w => Real.exp (C ⟨T, le_rfl⟩ w) * F.toFun T (B ⟨T, le_rfl⟩ w)) P
    := by
    refine ((hiI.add hiD).add (integrable_const (F.toFun 0 0))).congr ?_
    filter_upwards [heq] with w hw
    change ((∑ i, I i ⟨T, le_rfl⟩ w) + ∫ u, D u w ∂occupationTimeMeasure T) +
      F.toFun 0 0 = _
    linarith only [hw]
  refine ⟨hVin, hiEnd, hgen.integral_prod_left, ?_⟩
  calc
    _ = ∫ w, Real.exp (C ⟨T, le_rfl⟩ w) * F.toFun T (B ⟨T, le_rfl⟩ w) - F.toFun 0 0 ∂P := by
      rw [integral_sub hiEnd (integrable_const _), integral_const, probReal_univ, one_smul]
    _ = ∫ w, (∑ i, I i ⟨T, le_rfl⟩ w) + ∫ u, D u w ∂occupationTimeMeasure T ∂P := integral_congr_ae
      heq
    _ = ∫ w, ∫ u, D u w ∂occupationTimeMeasure T ∂P := by
      rw [integral_add hiI hiD, integral_finsetSum _ fun i _ => (hJmem i ⟨T, le_rfl⟩).integrable
        one_le_two]
      simp only [hmean, Finset.sum_const_zero, zero_add]
    _ = _ := (integral_integral_swap hgen).symm

end PathLaws
