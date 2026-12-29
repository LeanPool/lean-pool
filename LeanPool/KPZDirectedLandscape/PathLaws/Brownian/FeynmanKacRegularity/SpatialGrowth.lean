/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.SpatialDerivatives

/-!
# Exponential spatial growth of Feynman–Kac expectations and their derivatives

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The nested operator norm used to bound growth of second spatial derivatives. -/
noncomputable local instance spatialGrowthSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

/-- The real normed-space structure for the second derivative in the growth estimates. -/
noncomputable local instance spatialGrowthSecondDerivativeNormedSpace {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

/-- The partition and its first two spatial derivatives have a common
exponential envelope, uniform over the whole finite time interval. Constants
may depend on the smooth data but the spatial exponent is its given growth
rate. These are the fixed-scale domination bounds used in [BI-4.5]. -/
theorem feynmanKac_spatial_growth_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ ι,
      feynmanKac μ D q x ≠ ∞ ∧
      |(feynmanKac μ D q x).toReal| +
        ‖fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x‖ +
        ‖fderiv ℝ (fderiv ℝ (fun y => (feynmanKac μ D q y).toReal)) x‖ ≤
        C * Real.exp (D.growthRate * ∑ i, |x i|) := by
  let := hB.probability
  -- The time measure has mass q, including when q is zero.
  have hconst (q : ℝ≥0) :
      (∫ _u : Iic q, (D.derivativeBound : ℝ) ∂occupationTimeMeasure q) = q * D.derivativeBound := by
    rw [integral_const, FeynmanKacRegularityAux.occupationTimeMeasure_real_univ, smul_eq_mul]
  let K := 2 * Real.exp ((T : ℝ) * ((Fintype.card ι : ℝ) * D.growthRate) ^ 2 / 2)
  let C0 := Real.exp ((T : ℝ) * D.derivativeBound + D.growthIntercept) * K
  let cT : ℝ := (T : ℝ) * D.derivativeBound + D.derivativeBound
  let B : ℝ := 1 + 2 * cT + cT * cT
  have hcT : 0 ≤ cT := add_nonneg (mul_nonneg T.val_nonneg D.derivativeBound.val_nonneg)
      D.derivativeBound.val_nonneg
  have hB0 : 0 < B := by dsimp only [B]; positivity
  have hC0 : 0 < C0 := by dsimp only [C0, K]; positivity
  refine ⟨C0 * B, mul_pos hC0 hB0, ?_⟩
  intro q hq x
  obtain ⟨hi, _, _, hfinite, he⟩ := feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x
  have hfun : (fun y => (feynmanKac μ D q y).toReal) =
      (fun y => ∫ w, feynmanKacWeight D q y w ∂μ) :=
    funext fun y => (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq y).2.2.2.2
  obtain ⟨_, _, _, _, c, hc, hce, hderiv⟩ := feynmanKac_integral_derivatives D hB q hq
  have hcc : c ≤ cT := by
    rw [hce, hconst]
    exact add_le_add_left (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hq) D.derivativeBound.val_nonneg) _
  obtain ⟨hmi, hmb⟩ := brownian_endpoint_exp_sum_abs_le hB q hq D.growthRate
  let S := Real.exp (D.growthRate * ∑ i, |x i|)
  have hS : 0 < S := Real.exp_pos _
  -- The endpoint Gaussian moment gives the spatial envelope with the prescribed exponent.
  have hpoint (w) : feynmanKacWeight D q x w ≤
      Real.exp ((T : ℝ) * D.derivativeBound + D.growthIntercept) * S *
        Real.exp (D.growthRate * ∑ i, |w i q|) := by
    dsimp only [S]
    rw [feynmanKacWeight, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hl := feynmanKacWeight_log_bound D q x w
    rw [hconst] at hl
    have hqt := mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ T by exact_mod_cast hq)
      D.derivativeBound.val_nonneg
    exact hl.trans (add_le_add_left (add_le_add_left (add_le_add_left hqt _) _) _)
  have hupper : (∫ w, feynmanKacWeight D q x w ∂μ) ≤ C0 * S := by
    calc
      _ ≤ ∫ w, Real.exp ((T : ℝ) * D.derivativeBound + D.growthIntercept) * S *
          Real.exp (D.growthRate * ∑ i, |w i q|) ∂μ :=
        integral_mono hi (hmi.const_mul _) hpoint
      _ = Real.exp ((T : ℝ) * D.derivativeBound + D.growthIntercept) * S *
          (∫ w, Real.exp (D.growthRate * ∑ i, |w i q|) ∂μ) := integral_const_mul _ _
      _ ≤ Real.exp ((T : ℝ) * D.derivativeBound + D.growthIntercept) * S * K :=
        mul_le_mul_of_nonneg_left hmb (mul_nonneg (Real.exp_nonneg _) hS.le)
      _ = C0 * S := by dsimp only [C0]; ring
  have hF : 0 ≤ ∫ w, feynmanKacWeight D q x w ∂μ := integral_nonneg fun w => Real.exp_nonneg _
  have hsq : c + c * c ≤ cT + cT * cT :=
    add_le_add hcc (mul_le_mul hcc hcc hc hcT)
  refine ⟨hfinite, ?_⟩
  rw [hfun, he, abs_of_nonneg hF]
  calc
    _ ≤ (∫ w, feynmanKacWeight D q x w ∂μ) +
        (∫ w, feynmanKacWeight D q x w ∂μ) * cT +
        (∫ w, feynmanKacWeight D q x w ∂μ) * (cT + cT * cT) :=
      add_le_add (add_le_add_right ((hderiv x).1.trans (mul_le_mul_of_nonneg_left hcc hF)) _)
        ((hderiv x).2.trans (mul_le_mul_of_nonneg_left hsq hF))
    _ = (∫ w, feynmanKacWeight D q x w ∂μ) * B := by dsimp only [B]; ring
    _ ≤ (C0 * S) * B := mul_le_mul_of_nonneg_right hupper hB0.le
    _ = C0 * B * S := by ring

namespace FeynmanKacRegularityInternal

/-- The spatial growth bounds also give an exponential envelope in Euclidean norm; [BI-4.5]. -/
theorem feynmanKac_norm_growth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0} (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ) :
    ∃ C a : ℝ, 0 < C ∧ 0 ≤ a ∧ ∀ q : ℝ≥0, q ≤ T → ∀ x : EuclideanSpace ℝ ι,
      |(feynmanKac μ D q x).toReal| +
        ‖fderiv ℝ (fun y => (feynmanKac μ D q y).toReal) x‖ +
        ‖fderiv ℝ (fderiv ℝ (fun y => (feynmanKac μ D q y).toReal)) x‖ ≤
        C * Real.exp (a * ‖x‖) := by
  obtain ⟨C, hC, hb⟩ := feynmanKac_spatial_growth_provider μ ℱ T D hB
  refine ⟨C, D.growthRate * Fintype.card ι, hC, by positivity, ?_⟩
  intro q hq x
  have hn : ∑ i, |x i| ≤ (Fintype.card ι : ℝ) * ‖x‖ := by
    calc
      _ ≤ ∑ _i : ι, ‖x‖ := Finset.sum_le_sum fun i _ => by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      _ = _ := by simp
  exact (hb q hq x).2.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by
      convert! mul_le_mul_of_nonneg_left hn D.growthRate.val_nonneg using 1
      exact mul_assoc (D.growthRate : ℝ) (Fintype.card ι : ℝ) ‖x‖)) hC.le)

end FeynmanKacRegularityInternal

end PathLaws

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The common exponential spatial bound makes the potential-weighted Itô
identity integrable and gives zero mean to its stochastic term. This is the
fixed-spatial-section time increment in [BI-4.5]. -/
theorem brownian_weighted_spatial_ito {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))} {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    (V : C(EuclideanSpace ℝ ι, ℝ)) (b : ℝ) (hb : 0 ≤ b) (hV : ∀ z, |V z| ≤ b)
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 2 f)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hbound : ∀ z, ‖f z‖ + ‖fderiv ℝ f z‖ + ‖fderiv ℝ (fderiv ℝ f) z‖ ≤
      C * Real.exp (a * ‖z‖)) (x : EuclideanSpace ℝ ι) (s : ℝ≥0) (hs : s ≤ T) :
    (∀ u : Iic s, Integrable (fun w =>
      Real.exp (∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val) *
        ((1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u.val w)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      Real.exp (∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val) *
        (V (x + brownianVectorEval u.val w) * f (x + brownianVectorEval u.val w))) P) ∧
    (∀ w, ∀ u : Iic s, Integrable
      (fun v : Iic u.val => V (x + brownianVectorEval v.val w)) (occupationTimeMeasure u.val)) ∧
    Integrable (fun w => Real.exp (∫ u : Iic s, V (x + brownianVectorEval u.val w)
      ∂occupationTimeMeasure s) * f (x + brownianVectorEval s w)) P ∧
    Integrable (fun u : Iic s => ∫ w,
      Real.exp (∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val) *
        ((1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u.val w)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
      Real.exp (∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val) *
        (V (x + brownianVectorEval u.val w) * f (x + brownianVectorEval u.val w)) ∂P)
      (occupationTimeMeasure s) ∧
    (∫ w, Real.exp (∫ u : Iic s, V (x + brownianVectorEval u.val w) ∂occupationTimeMeasure s) *
        f (x + brownianVectorEval s w) ∂P) - f x =
      ∫ u : Iic s, (∫ w,
        Real.exp (∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val)
            *
          ((1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ f) (x + brownianVectorEval u.val w)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        Real.exp (∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val)
            *
          (V (x + brownianVectorEval u.val w) * f (x + brownianVectorEval u.val w)) ∂P)
        ∂occupationTimeMeasure s := by
  let := hB.probability
  let B := fun u : Iic s => fun w : ι → C(ℝ≥0, ℝ) => brownianVectorEval u.val w
  let F := (C12Function.ofSpatial s f hf).translate x
  let W : (ι → C(ℝ≥0, ℝ)) → C(Iic s, ℝ) := fun w =>
    ⟨fun u => V (x + brownianVectorEval u.val w),
      V.continuous.comp (continuous_const.add (vectorPathOn s w).continuous)⟩
  have hWa (u : Iic s) : Measurable[ℱ u.val] (fun w => W w u) :=
    V.continuous.measurable.comp (measurable_const.add ((hB.restrict_provider hs).adapted u))
  -- Express each running integral on its own finite time carrier.
  let A := fun u w => ∫ v in Iic u, W w v ∂occupationTimeMeasure s
  have hAeq (u : Iic s) (w) : A u w =
      ∫ v : Iic u.val, V (x + brownianVectorEval v.val w) ∂occupationTimeMeasure u.val :=
    (time_integral_restrictHorizon u (W w) (W w).continuous).2.2.symm
  have hAc : Continuous (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) => A p.1 p.2) := by
    have hc : Continuous (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) =>
        ∫ v : Iic p.1.val, V (x + brownianVectorEval v.val p.2) ∂occupationTimeMeasure p.1.val) :=
      (continuous_potential_integral V).2.comp
        (continuous_fst.subtypeVal.prodMk (continuous_const.prodMk continuous_snd))
    exact hc.congr (fun p => (hAeq p.1 p.2).symm)
  have hAe (u : Iic s) (w) : Real.exp (A u w) ≤ Real.exp ((T : ℝ) * b) := by
    rw [hAeq]
    exact (exp_potential_integral_le V b hb hV T u.val (u.property.trans hs) x w).2
  let N := fun z => ‖f z‖ + ‖fderiv ℝ f z‖ + ‖fderiv ℝ (fderiv ℝ f) z‖
  -- One Brownian prefix envelope controls the weighted spatial jets and their squares.
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖vectorPathOn T w‖
  let L := fun w => (Real.exp ((T : ℝ) * b) * C * Real.exp (a * ‖x‖)) * Real.exp (a * R w)
  have hLi : Integrable L P := (exp_prefix_norm_integrable hB a ha).const_mul _
  have hLsq : Integrable (fun w => L w ^ 2) P := by
    have he (w) : L w ^ 2 = (Real.exp ((T : ℝ) * b) * C * Real.exp (a * ‖x‖)) ^ 2 *
        Real.exp ((2 * a) * R w) := by
      dsimp only [L]
      have hexp : Real.exp ((2 * a) * R w) = Real.exp (a * R w) ^ 2 := by
        rw [mul_assoc]
        exact Real.exp_natCast_mul 2 (a * R w)
      rw [mul_pow, hexp]
    simp_rw [he]
    exact (exp_prefix_norm_integrable hB (2 * a) (by positivity)).const_mul _
  have hL (u : Iic s) (w) : Real.exp (A u w) * N (x + B u w) ≤ L w := by
    have hn : ‖x + B u w‖ ≤ ‖x‖ + R w := (norm_add_le _ _).trans
      (add_le_add_right ((vectorPathOn T w).norm_coe_le_norm ⟨u.val, u.property.trans hs⟩) ‖x‖)
    calc
      _ ≤ Real.exp ((T : ℝ) * b) * (C * Real.exp (a * ‖x + B u w‖)) :=
        mul_le_mul (hAe u w) (hbound _) (by positivity) (Real.exp_nonneg _)
      _ ≤ Real.exp ((T : ℝ) * b) * (C * Real.exp (a * (‖x‖ + R w))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hn ha)) hC) (Real.exp_nonneg _)
      _ = L w := by dsimp only [L]; rw [mul_add, Real.exp_add]; ring
  have hgrad (u : Iic s) (w) (i : ι) :
      F.gradient u (B u w) (EuclideanSpace.single i 1) =
      fderiv ℝ f (x + B u w) (EuclideanSpace.single i 1) := by
    rw [C12Function.translate_gradient]
    rfl
  let H := fun i u w => Real.exp (A u w) * F.gradient u (B u w) (EuclideanSpace.single i 1)
  have hHa (i : ι) (u : Iic s) : Measurable[ℱ u.val] (H i u) :=
    (measurable_time_integral_of_continuous_adapted W hWa u).exp.mul
      ((F.continuous_gradient.clm_apply continuous_const).measurable.comp
        (measurable_const.prodMk ((hB.restrict_provider hs).adapted u)))
  have hHc (i : ι) : ∀ᵐ w ∂P, Continuous (fun u => H i u w) := by
    apply Filter.Eventually.of_forall
    intro w
    exact (hAc.comp (continuous_id.prodMk continuous_const)).rexp.mul
      ((F.continuous_gradient.clm_apply continuous_const).comp
        (continuous_id.prodMk (vectorPathOn s w).continuous))
  have hHb (i : ι) (u : Iic s) (w) : ‖H i u w‖ ≤ L w := by
    dsimp only [H]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hgrad]
    have hd : ‖fderiv ℝ f (x + B u w) (EuclideanSpace.single i 1)‖ ≤ N (x + B u w) := by
      have h := ContinuousLinearMap.le_opNorm (fderiv ℝ f (x + B u w)) (EuclideanSpace.single i 1)
      simp only [PiLp.norm_single, norm_one, mul_one] at h
      exact h.trans (by
        dsimp only [N]
        linarith only [norm_nonneg (f (x + B u w)), norm_nonneg (fderiv ℝ (fderiv ℝ f) (x + B u
          w))])
    exact (mul_le_mul_of_nonneg_left hd (Real.exp_nonneg _)).trans (hL u w)
  -- Continuous adapted gradients are square integrable in time and probability.
  have hsq (i : ι) : Integrable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) =>
      if hz : z.1 ≤ s then H i ⟨z.1, hz⟩ z.2 ^ 2 else 0) (timeProbabilityMeasure s P) := by
    have hm := (aestronglyMeasurable_finiteHorizon_extension (H i) (hHa i) (hHc i)).pow 2
    have hm' : AEStronglyMeasurable (fun z : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) =>
        if hz : z.1 ≤ s then H i ⟨z.1, hz⟩ z.2 ^ 2 else 0) (timeProbabilityMeasure s P) := by
      apply hm.congr
      apply Filter.Eventually.of_forall
      intro z
      change (if hz : z.1 ≤ s then H i ⟨z.1, hz⟩ z.2 else 0) ^ 2 =
        (if hz : z.1 ≤ s then H i ⟨z.1, hz⟩ z.2 ^ 2 else 0)
      by_cases hz : z.1 ≤ s
      · rw [dite_eq_left hz, dite_eq_left hz]
      · rw [dite_eq_right hz, dite_eq_right hz, zero_pow two_ne_zero]
    apply (hLsq.comp_snd (Measure.map Real.toNNReal (volume.restrict (Icc 0 (s : ℝ))))).mono' hm'
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc s P] with z hz
    rw [dite_eq_left hz.2, Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by dsimp only [L]; positivity)).mpr
      (by simpa only [Real.norm_eq_abs] using hHb i ⟨z.1, hz.2⟩ z.2)
  let K : ℝ := (1 / 2 : ℝ) * Fintype.card ι + b
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hgenval (u : Iic s) (w) : F.generator 1 u (B u w) =
      (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ f) (x + B u w)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [C12Function.translate_generator]
    simp only [C12Function.generator, C12Function.ofSpatial, spatialHessian,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, zero_add, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hgenb (u : Iic s) (w) : ‖Real.exp (A u w) *
      (F.generator 1 u (B u w) + W w u * F.toFun (u.val : ℝ) (B u w))‖ ≤ K * L w := by
    have hNf : ‖f (x + B u w)‖ ≤ N (x + B u w) := by
      dsimp only [N]
      linarith only [norm_nonneg (fderiv ℝ f (x + B u w)), norm_nonneg (fderiv ℝ (fderiv ℝ f) (x + B
        u w))]
    have hNh : ‖fderiv ℝ (fderiv ℝ f) (x + B u w)‖ ≤ N (x + B u w) := by
      dsimp only [N]
      linarith only [norm_nonneg (f (x + B u w)), norm_nonneg (fderiv ℝ f (x + B u w))]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hg : ‖F.generator 1 u (B u w)‖ ≤ ((1 / 2 : ℝ) * Fintype.card ι) * N (x + B u w) := by
      rw [hgenval, norm_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (norm_euclidean_trace_le _) (by norm_num)).trans
        (by simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left hNh
          (by positivity : 0 ≤ (1 / 2 : ℝ) * Fintype.card ι)))
    have hp : ‖W w u * F.toFun (u.val : ℝ) (B u w)‖ ≤ b * N (x + B u w) := by
      rw [norm_mul]
      exact mul_le_mul (hV _) hNf (norm_nonneg _) hb
    calc
      _ ≤ Real.exp (A u w) * (K * N (x + B u w)) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ((add_le_add hg hp).trans_eq ?_))
          (Real.exp_nonneg _)
        dsimp only [K]
        ring
      _ = K * (Real.exp (A u w) * N (x + B u w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL u w) hK
  -- The same integrable envelope controls each Brownian section and the product integral.
  have hmap : Continuous (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) => (p.1, B p.1 p.2)) :=
    continuous_fst.prodMk (continuous_brownianVectorEval.comp (continuous_fst.subtypeVal.prodMk
      continuous_snd))
  have hc : Continuous (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) => Real.exp (A p.1 p.2) *
      (F.generator 1 p.1 (B p.1 p.2) + W p.2 p.1 * F.toFun (p.1.val : ℝ) (B p.1 p.2))) :=
    hAc.rexp.mul (((F.continuous_generator 1).comp hmap).add
      ((V.continuous.comp (continuous_const.add hmap.snd)).mul (F.continuous.comp hmap)))
  have hsection (u : Iic s) : Integrable (fun w => Real.exp (A u w) *
      (F.generator 1 u (B u w) + W w u * F.toFun (u.val : ℝ) (B u w))) P :=
    (hLi.const_mul K).mono' (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => hgenb u w)
  have hgen : Integrable (fun p : Iic s × (ι → C(ℝ≥0, ℝ)) => Real.exp (A p.1 p.2) *
      (F.generator 1 p.1 (B p.1 p.2) + W p.2 p.1 * F.toFun (p.1.val : ℝ) (B p.1 p.2)))
      ((occupationTimeMeasure s).prod P) :=
    ((hLi.const_mul K).comp_snd (occupationTimeMeasure s)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hgenb p.1 p.2)
  obtain ⟨_, hi, htime, he⟩ := ito_integrating_factor_expectation (hB.restrict_provider hs) F W hWa
    hsq hgen
  change Integrable (fun w => Real.exp (A ⟨s, le_rfl⟩ w) *
    F.toFun s (B ⟨s, le_rfl⟩ w)) P at hi
  change Integrable (fun u : Iic s => ∫ w, Real.exp (A u w) *
    (F.generator 1 u (B u w) + W w u * F.toFun (u.val : ℝ) (B u w)) ∂P)
    (occupationTimeMeasure s) at htime
  change (∫ w, Real.exp (A ⟨s, le_rfl⟩ w) * F.toFun s (B ⟨s, le_rfl⟩ w) ∂P) - F.toFun 0 0 =
    ∫ u : Iic s, (∫ w, Real.exp (A u w) *
      (F.generator 1 u (B u w) + W w u * F.toFun (u.val : ℝ) (B u w)) ∂P)
      ∂occupationTimeMeasure s at he
  simp only [hAeq, hgenval] at hsection hi htime he
  refine ⟨?_, fun w u => (exp_potential_integral_le V b hb hV T u.val (u.property.trans hs) x w).1,
    ?_, ?_, ?_⟩
  · intro u
    simpa only [F, B, W, ContinuousMap.coe_mk, C12Function.translate, C12Function.ofSpatial,
      mul_add] using hsection u
  · simpa only [F, B, C12Function.translate, C12Function.ofSpatial] using hi
  · simpa only [F, B, W, ContinuousMap.coe_mk, C12Function.translate, C12Function.ofSpatial,
    mul_add] using htime
  · simpa only [F, B, W, ContinuousMap.coe_mk, C12Function.translate, C12Function.ofSpatial,
    add_zero, mul_add] using he

end PathLaws.FeynmanKacRegularityAux
