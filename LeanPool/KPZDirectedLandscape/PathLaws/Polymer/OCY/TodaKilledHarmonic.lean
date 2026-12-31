/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Polymer.OCY.TodaGroundState
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacStoppedProductAux

/-! # Toda killed harmonic -/

@[expose] public section

/-! # Preservation of the Whittaker ground state by killed Brownian motion

Sources: Corwin–Hammond, `genthsec`, `Neilprop`, and `e.QTLHgen`;
O'Connell, Section 2, the equation following `ior` and `i1`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal

namespace PathLaws.Polymer.OCY

-- Integrating the product majorant leaves a constant independent of the last row.
private theorem whittaker_scaled_integral_exp_bound (N : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : TodaState N,
      (∫ u : TriangleCoordinates N, Real.exp (-a * whittakerEnergy N x u)) ≤
        C * Real.exp (a * ‖x‖) := by
  let D : ℝ := ((Fintype.card (Σ k : Fin N, Fin (k.val + 1)) + 1 : ℕ) : ℝ) *
    (N + 1 : ℕ)
  have hD : 0 < D := by dsimp only [D]; positivity
  let g : TriangleCoordinates N → ℝ := fun u => ∏ i, Real.exp (-(a / D) * |u i|)
  have hg : Integrable g := Integrable.fintype_prod fun _ =>
    integrable_exp_neg_mul_abs (a / D) (div_pos ha hD)
  refine ⟨∫ u, g u, integral_nonneg (fun u => Finset.prod_nonneg
    (fun _ _ => Real.exp_nonneg _)), ?_⟩
  intro x
  calc
    _ ≤ ∫ u, Real.exp (a * ‖x‖) * g u :=
      integral_mono (whittaker_weight_integrable N x a ha) (hg.const_mul _)
        (fun u => whittaker_weight_le N x u a ha.le)
    _ = _ := by rw [integral_const_mul, mul_comm]

/-- O'Connell, `if`: the guarded Whittaker values and their first differential
have exponential growth, with constants depending only on the rank. -/
theorem whittaker_values_exp_growth (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ψ : TodaState N → ℝ,
      (∀ x, whittakerValue N x (ψ x)) → ∀ x,
        |ψ x| ≤ C * Real.exp ‖x‖ ∧ ‖fderiv ℝ ψ x‖ ≤ C * Real.exp ‖x‖ := by
  obtain ⟨C₀, hC₀, hb₀⟩ := whittaker_scaled_integral_exp_bound N 1 zero_lt_one
  obtain ⟨C₁, hC₁, hb₁⟩ := whittaker_scaled_integral_exp_bound N (1 / 2) (by norm_num)
  let A : ℝ := 2 * Real.exp (1 / 2)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C₀ + A * C₁, add_nonneg hC₀ (mul_nonneg hA hC₁), ?_⟩
  intro ψ hψ x
  constructor
  · rw [abs_of_pos (hψ x).2.1, (hψ x).2.2]
    have hb := hb₀ x
    simp only [neg_one_mul, one_mul] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg hA hC₁)) (Real.exp_nonneg _))
  · have hd := (whittaker_values_iteratedFDeriv N ψ hψ).2 1 x
    have hb : ‖iteratedFDeriv ℝ 1 ψ x‖ ≤ A *
        ∫ u : TriangleCoordinates N, Real.exp (-(1 / 2 : ℝ) * whittakerEnergy N x u) := by
      rw [hd, ← integral_const_mul]
      apply norm_integral_le_of_norm_le
        ((whittaker_weight_integrable N x (1 / 2) (by norm_num)).const_mul A)
      apply ae_of_all
      intro u
      simpa only [Nat.factorial_one, Nat.cast_one, pow_one, mul_one, one_mul, A] using
        norm_iteratedFDeriv_whittaker_weight_exp_bound N u 1 x
    rw [norm_iteratedFDeriv_one] at hb
    calc
      _ ≤ A * (C₁ * Real.exp ((1 / 2 : ℝ) * ‖x‖)) :=
        hb.trans (mul_le_mul_of_nonneg_left (hb₁ x) hA)
      _ ≤ A * (C₁ * Real.exp ‖x‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (by linarith only [norm_nonneg x])) hC₁) hA
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) (Real.exp_nonneg _)

-- The canonical finite-coordinate equivalence preserves the coordinate directions.
private theorem euclidean_hessian_diagonal (N : ℕ) (ψ : TodaState N → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (x : TodaState N)
    (z : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin (N + 1)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (N + 1)) =>
      ψ (x + EuclideanSpace.equiv (Fin (N + 1)) ℝ y))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1))
        (x + EuclideanSpace.equiv (Fin (N + 1)) ℝ z) (Pi.single i 1) := by
  let q : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] TodaState N :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toContinuousLinearMap
  have hs : ContDiff ℝ ∞ (fun y => ψ (x + y)) := hψ.comp (contDiff_const.add contDiff_id)
  have hd := q.iteratedFDeriv_comp_right hs z (i := 2) (by norm_num)
  have he := congrArg (fun L => L (fun _ => EuclideanSpace.single i 1)) hd
  rw [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left] at he
  have hsingle : q (EuclideanSpace.single i 1) = Pi.single i 1 := rfl
  simp only [hsingle] at he
  have hdiff := hψ.differentiable_iteratedFDeriv
    (show (1 : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.natCast_lt_top 1)
      (x + q z)
  have hdiag := hdiff.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 => Pi.single i 1)
  simpa only [Function.comp_def, iteratedFDeriv_one_apply, Fin.tail, q,
    ContinuousLinearEquiv.coe_coe] using he.trans hdiag

private noncomputable def killingPotential (N : ℕ) (x : TodaState N) : ℝ :=
  ∑ i : Fin N, Real.exp (x i.succ - x i.castSucc)

private theorem killingPotential_continuous (N : ℕ) : Continuous (killingPotential N) := by
  unfold killingPotential
  fun_prop

private theorem killingPotential_nonneg (N : ℕ) (x : TodaState N) :
    0 ≤ killingPotential N x := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _

private theorem killed_expectation (N : ℕ) (ψ : TodaState N → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hψ : ∀ x, whittakerValue N x (ψ x))
    (hz : ∀ x, (∑ i : Fin (N + 1), fderiv ℝ
      (fun z => fderiv ℝ ψ z (Pi.single i 1)) x (Pi.single i 1)) -
        2 * killingPotential N x * ψ x = 0)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) (T : ℝ≥0) :
    let L := fun w : InputPaths N => Real.exp (-(∫ u : Iic T,
      killingPotential N (fun i => x i + w i u.val) ∂occupationTimeMeasure T)) *
        ψ (fun i => x i + w i T)
    Integrable L (brownianInputLaw N W) ∧
      (∫ w, L w ∂brownianInputLaw N W) = ψ x := by
  classical
  let P := brownianInputLaw N W
  let q : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] TodaState N :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toContinuousLinearMap
  let B := fun u : Iic T => fun w : InputPaths N => brownianVectorEval u.val w
  have hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin (N + 1)))
      1 T B P := isBrownianVectorOn_pi_provider (fun _ => W) (fun _ => hW) T
  let f := fun z : EuclideanSpace ℝ (Fin (N + 1)) => ψ (x + q z)
  have hf : ContDiff ℝ ∞ f := hs.comp (contDiff_const.add q.contDiff)
  let F := C12Function.ofSpatial T f (hf.of_le (by norm_num))
  let V : InputPaths N → C(Iic T, ℝ) := fun w =>
    ⟨fun u => -killingPotential N (x + q (B u w)),
      ((killingPotential_continuous N).comp (continuous_const.add
        (q.continuous.comp (FeynmanKacRegularityAux.vectorPathOn T w).continuous))).neg⟩
  have hV (u : Iic T) : Measurable[brownianVectorNaturalFiltration u.val]
      (fun w => V w u) :=
    (((killingPotential_continuous N).measurable.comp
      (measurable_const.add (q.continuous.measurable.comp (hB.adapted u))))).neg
  -- Identity covariance contracts exactly the diagonal Pi-coordinate Hessians.
  have hcancel (u : Iic T) (w : InputPaths N) :
      F.generator 1 u (B u w) = -V w u * F.toFun (u.val : ℝ) (B u w) := by
    change 0 + (1 / 2 : ℝ) * ∑ i, ∑ j,
      (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) i j *
        fderiv ℝ (fderiv ℝ f) (B u w) (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) = _
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, zero_add,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hd (i : Fin (N + 1)) : fderiv ℝ (fderiv ℝ f) (B u w)
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ ψ y (Pi.single i 1))
          (x + q (B u w)) (Pi.single i 1) := by
      simpa only [f, q, ContinuousLinearEquiv.coe_coe] using
        euclidean_hessian_diagonal N ψ hs x (B u w) i
    simp_rw [hd]
    have he := hz (x + q (B u w))
    change _ = -(-killingPotential N (x + q (B u w))) * ψ (x + q (B u w))
    linarith only [he]
  let A := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
  let L := fun u w => Real.exp (A u w) * F.toFun (u.val : ℝ) (B u w)
  let H := fun i u w => Real.exp (A u w) *
    F.gradient u (B u w) (EuclideanSpace.single i 1)
  -- The negative potential gives a killing factor bounded by one at every prefix.
  have hAe (u : Iic T) (w : InputPaths N) : Real.exp (A u w) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact integral_nonpos fun v => neg_nonpos.mpr (killingPotential_nonneg N _)
  have hVin (w : InputPaths N) : Integrable (V w) (occupationTimeMeasure T) :=
    (V w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hLa (u : Iic T) : Measurable[brownianVectorNaturalFiltration u.val] (L u) :=
    (measurable_time_integral_of_continuous_adapted V hV u).exp.mul
      (hf.continuous.measurable.comp (hB.adapted u))
  have hHa (i : Fin (N + 1)) (u : Iic T) :
      Measurable[brownianVectorNaturalFiltration u.val] (H i u) :=
    (measurable_time_integral_of_continuous_adapted V hV u).exp.mul
      ((F.continuous_gradient.clm_apply continuous_const).measurable.comp
        (measurable_const.prodMk (hB.adapted u)))
  have hHc (i : Fin (N + 1)) : ∀ᵐ w ∂P, Continuous (fun u => H i u w) := by
    apply ae_of_all
    intro w
    exact (continuous_time_cumulative_of_integrable (V w) (hVin w)).rexp.mul
      ((F.continuous_gradient.clm_apply continuous_const).comp
        (continuous_id.prodMk (FeynmanKacRegularityAux.vectorPathOn T w).continuous))
  obtain ⟨C, hC, hgrowth⟩ := whittaker_values_exp_growth N
  have hb := hgrowth ψ hψ
  let R := fun w : InputPaths N => ‖FeynmanKacRegularityAux.vectorPathOn T w‖
  let G := fun w => (C * Real.exp ‖x‖) * Real.exp (R w)
  have hGi : Integrable G P := by
    simpa only [one_mul] using
      (FeynmanKacRegularityAux.exp_prefix_norm_integrable hB 1 zero_le_one).const_mul
        (C * Real.exp ‖x‖)
  have hGsq : Integrable (fun w => G w ^ 2) P := by
    have he (w : InputPaths N) : G w ^ 2 = (C * Real.exp ‖x‖) ^ 2 * Real.exp (2 * R w) := by
      dsimp only [G]
      rw [mul_pow]
      congr 1
      exact (Real.exp_natCast_mul 2 (R w)).symm
    simp_rw [he]
    exact (FeynmanKacRegularityAux.exp_prefix_norm_integrable hB 2 (by norm_num)).const_mul _
  have hn (u : Iic T) (w : InputPaths N) : ‖x + q (B u w)‖ ≤ ‖x‖ + R w := by
    apply (norm_add_le _ _).trans
    apply add_le_add le_rfl
    have hq : ‖q (B u w)‖ ≤ ‖B u w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (B u w) i
    exact hq.trans ((FeynmanKacRegularityAux.vectorPathOn T w).norm_coe_le_norm u)
  have hbound (u : Iic T) (w : InputPaths N) :
      C * Real.exp ‖x + q (B u w)‖ ≤ G w := by
    calc
      _ ≤ C * Real.exp (‖x‖ + R w) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hn u w)) hC
      _ = _ := by rw [Real.exp_add, ← mul_assoc]
  -- The integrated Whittaker bounds control both the literal density and the gradients.
  have hLb (u : Iic T) (w : InputPaths N) : ‖L u w‖ ≤ G w := by
    change ‖Real.exp (A u w) * ψ (x + q (B u w))‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hAe u w)).trans ((hb _).1.trans (hbound u w))
  have hd (z : EuclideanSpace ℝ (Fin (N + 1))) :
      fderiv ℝ f z = (fderiv ℝ ψ (x + q z)).comp q :=
    ((hs.differentiable (by simp) _).hasFDerivAt.comp z
      (q.hasFDerivAt.const_add x)).fderiv
  have hHb (i : Fin (N + 1)) (u : Iic T) (w : InputPaths N) : ‖H i u w‖ ≤ G w := by
    change ‖Real.exp (A u w) * fderiv ℝ f (B u w) (EuclideanSpace.single i 1)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hd,
      ContinuousLinearMap.comp_apply]
    have he : q (EuclideanSpace.single i 1) = Pi.single i 1 := rfl
    rw [he]
    have hv := (fderiv ℝ ψ (x + q (B u w))).le_opNorm (Pi.single i 1)
    have hv' : ‖(Pi.single i 1 : TodaState N)‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro j
      simp only [Pi.single_apply]
      split <;> norm_num
    have hb' := hv.trans ((mul_le_of_le_one_right (norm_nonneg _) hv').trans
      ((hb _).2.trans (hbound u w)))
    exact (mul_le_of_le_one_left (norm_nonneg _) (hAe u w)).trans hb'
  have hLi : Integrable (L ⟨T, le_rfl⟩) P :=
    hGi.mono' ((hLa ⟨T, le_rfl⟩).mono
      (brownianVectorNaturalFiltration.le T) le_rfl).aestronglyMeasurable
        (ae_of_all _ (hLb ⟨T, le_rfl⟩))
  -- The same envelope at doubled exponent is integrable over time and probability.
  have hsq (i : Fin (N + 1)) : Integrable (fun z : ℝ≥0 × InputPaths N =>
      if hz : z.1 ≤ T then H i ⟨z.1, hz⟩ z.2 ^ 2 else 0) (timeProbabilityMeasure T P) := by
    have hm := (aestronglyMeasurable_finiteHorizon_extension (H i) (hHa i) (hHc i)).pow 2
    have hm' : AEStronglyMeasurable (fun z : ℝ≥0 × InputPaths N =>
        if hz : z.1 ≤ T then H i ⟨z.1, hz⟩ z.2 ^ 2 else 0) (timeProbabilityMeasure T P) := by
      apply hm.congr
      apply ae_of_all
      intro z
      change (if hz : z.1 ≤ T then H i ⟨z.1, hz⟩ z.2 else 0) ^ 2 =
        (if hz : z.1 ≤ T then H i ⟨z.1, hz⟩ z.2 ^ 2 else 0)
      split
      · rfl
      · exact zero_pow two_ne_zero
    apply (hGsq.comp_snd (Measure.map Real.toNNReal
      (volume.restrict (Icc (0 : ℝ) (T : ℝ))))).mono' hm'
    filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T P] with z hz
    rw [dite_eq_left hz.2, Real.norm_eq_abs, abs_sq, ← sq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (by dsimp only [G]; positivity)).mpr
      (by simpa only [Real.norm_eq_abs] using hHb i ⟨z.1, hz.2⟩ z.2)
  -- Apply the prescribed local Itô formula, then globalize each stochastic integral.
  obtain ⟨I, hI, hformula⟩ := ito_integrating_factor_local hB F V hV hcancel
  choose J _ hJ hJmem using fun i => (hI i).of_integrable_sq_provider (hHa i) (hHc i) (hsq i)
  have hzero := ae_all_iff.mpr fun i => (hJ i).memLp_and_zero_provider.2
  have hmean (i : Fin (N + 1)) : (∫ w, I i ⟨T, le_rfl⟩ w ∂P) = 0 :=
    (integral_congr_ae ((hJ i).2.2 ⟨T, le_rfl⟩)).trans
      (integral_brownianIntegralL2_provider hB i ⟨T, le_rfl⟩ (J i)).2
  have hA0 (w : InputPaths N) : A ⟨0, T.val_nonneg⟩ w = 0 := by
    have he := (time_integral_restrictHorizon (⟨0,
        T.val_nonneg⟩ : Iic T) (V w) (V w).continuous).2.2
    simpa only [OccupationExponential.occupationTimeMeasure_zero, integral_zero_measure] using
      he.symm
  have heq : (fun w => L ⟨T, le_rfl⟩ w - ψ x) =ᵐ[P]
      (fun w => ∑ i, I i ⟨T, le_rfl⟩ w) := by
    filter_upwards [hformula, hB.zero, hzero] with w hw hb hz'
    have he := hw ⟨0, T.val_nonneg⟩ ⟨T, le_rfl⟩ T.val_nonneg
    change L ⟨T, le_rfl⟩ w - L ⟨0, T.val_nonneg⟩ w = _ at he
    simpa only [L, F, C12Function.ofSpatial, f, hA0, Real.exp_zero, one_mul,
      hb, map_zero, add_zero, hz', sub_zero] using he
  have hEL : (∫ w, L ⟨T, le_rfl⟩ w ∂P) = ψ x := by
    have he := integral_congr_ae heq
    rw [integral_sub hLi (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_finsetSum _ (fun i _ => (hJmem i ⟨T, le_rfl⟩).integrable one_le_two)] at he
    simp only [hmean, Finset.sum_const_zero] at he
    exact sub_eq_zero.mp he
  have hterminal : L ⟨T, le_rfl⟩ = fun w : InputPaths N =>
      Real.exp (-(∫ u : Iic T, killingPotential N (fun i => x i + w i u.val)
        ∂occupationTimeMeasure T)) * ψ (fun i => x i + w i T) := by
    funext w
    have hfull : (Iic (⟨T, le_rfl⟩ : Iic T)) = univ := by
      ext u
      exact ⟨fun _ => mem_univ _, fun _ => u.property⟩
    dsimp only [L, A]
    rw [hfull, Measure.restrict_univ]
    change Real.exp (∫ u : Iic T, -killingPotential N (fun i => x i + w i u.val)
      ∂occupationTimeMeasure T) * ψ (fun i => x i + w i T) = _
    rw [integral_neg]
  exact ⟨hterminal ▸ hLi, hterminal ▸ hEL⟩

/-- Corwin–Hammond, `genthsec` and `e.QTLHgen`: killed standard Brownian motion
preserves the zero-drift Whittaker function. The same smooth guarded witness
works for every Brownian law, starting state, and finite time, including zero.
Both versions of the actual time integral carry integrability certificates. -/
theorem exists_smooth_whittaker_killed_harmonic (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittakerValue N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure → ∀ (x : TodaState N) (t : ℝ≥0),
        (∀ w : InputPaths N,
          Integrable (fun u : Iic t => ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ u.val) - (x i.castSucc + w i.castSucc u.val)))
            (occupationTimeMeasure t) ∧
          IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
        Integrable (fun w : InputPaths N =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t)) (brownianInputLaw N W) ∧
        (∫ w : InputPaths N,
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) ∂brownianInputLaw N W) = ψ x := by
  -- Choose the ground state before the law, start, and horizon.
  obtain ⟨ψ, hs, hψ, hz⟩ := exists_smooth_whittaker_ground_state N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW x t
  obtain ⟨hi, he⟩ := killed_expectation N ψ hs hψ hz W hW x t
  -- The occupation integral is the literal finite real interval integral.
  have ht (w : InputPaths N) := FeynmanKacRegularityAux.occupation_integral_eq_interval
    (fun s : ℝ => killingPotential N (fun i => x i + w i s.toNNReal))
    (by unfold killingPotential; fun_prop) t
  have heq (w : InputPaths N) :
      Real.exp (-(∫ u : Iic t, killingPotential N (fun i => x i + w i u.val)
        ∂occupationTimeMeasure t)) * ψ (fun i => x i + w i t) =
      Real.exp (-(∫ s : ℝ in 0..(t : ℝ), killingPotential N
        (fun i => x i + w i s.toNNReal))) * ψ (fun i => x i + w i t) := by
    have hh := (ht w).2.2
    simp only [Real.toNNReal_coe] at hh
    rw [hh]
  refine ⟨fun w => ?_, hi.congr (ae_of_all _ heq), ?_⟩
  · have hh := ht w
    simp only [Real.toNNReal_coe, killingPotential] at hh
    exact ⟨hh.1, hh.2.1⟩
  · exact (integral_congr_ae (ae_of_all _ fun w => (heq w).symm)).trans he

end PathLaws.Polymer.OCY

end
