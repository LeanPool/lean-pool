/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.Continuity
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.SpatialGrowth
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.Markov

/-!
# The Feynman–Kac PDE and logarithmic PDE on the closed slab

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- The nested operator norm used for second derivatives on the closed slab. -/
noncomputable local instance closedSlabSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedAddCommGroup

/-- The scalar action on the nested operator space for closed-slab derivatives. -/
noncomputable local instance closedSlabSecondDerivativeNormedSpace {E F : Type*} [NormedAddCommGroup
  E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := ContinuousLinearMap.toNormedSpace

open FeynmanKacRegularityInternal

namespace FeynmanKacRegularityInternal

/-- The Euclidean Laplacian is the coordinate trace of the second derivative; [BI-4.5]. -/
theorem laplacian_euclidean_formula {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    Laplacian.laplacian f x = ∑ i, fderiv ℝ (fderiv ℝ f) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun ι
    ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]

end FeynmanKacRegularityInternal

/-- Endpoint-inclusive classical regularity of the literal expectation:
continuous time derivative and two spatial derivatives, the heat equation
with potential, and the initial value. The ambient-time witness only expresses
within derivatives on the closed slab; no off-domain function is defined.
This is the regularity needed by the density Itô computation in [BI-4.5]. -/
theorem feynmanKac_pde_closed_slab_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ) :
    (∀ q : ℝ≥0, q ≤ T → ∀ x, 0 < feynmanKac μ D q x ∧ feynmanKac μ D q x ≠ ∞) ∧
    ∃ H : ℝ → EuclideanSpace ℝ ι → ℝ,
      (∀ q : ℝ≥0, q ≤ T → ∀ x, H q x = (feynmanKac μ D q x).toReal) ∧
      IsC12OnClosedSlab T H (fun q x =>
        (1 / 2 : ℝ) * Laplacian.laplacian (H q) x + D.potential x * H q x) ∧
      (∀ x, H 0 x = Real.exp (D.terminalLog x)) := by
  let := hB.probability
  let τ : ℝ → Iic T := fun r => ⟨min r.toNNReal T, min_le_right _ _⟩
  have hτ : Continuous τ := (continuous_real_toNNReal.min continuous_const).subtype_mk _
  -- The common pathwise envelope gives continuity of all spatial jets.
  obtain ⟨hc0, hc1, hc2⟩ := feynmanKac_jet_continuity D hB
  have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ ι => (τ p.1, p.2)) :=
    (hτ.comp continuous_fst).prodMk continuous_snd
  let CH : C(ℝ × EuclideanSpace ℝ ι, ℝ) := ⟨_, hc0.comp hmap⟩
  let H := fun (r : ℝ) (x : EuclideanSpace ℝ ι) => CH (r, x)
  have hdef (r : ℝ) : H r = fun x => (feynmanKac μ D (τ r).val x).toReal := rfl
  have heq (q : ℝ≥0) (hq : q ≤ T) (x) : H q x = (feynmanKac μ D q x).toReal := by
    rw [hdef]
    dsimp only [τ]
    rw [Real.toNNReal_coe, min_eq_left hq]
  have hH : Continuous (fun p : ℝ × EuclideanSpace ℝ ι => H p.1 p.2) := CH.continuous
  have hD : Continuous (fun p : ℝ × EuclideanSpace ℝ ι => fderiv ℝ (H p.1) p.2) :=
    (hc1.comp hmap).congr (fun p => by rw [hdef]; rfl)
  have hDD : Continuous (fun p : ℝ × EuclideanSpace ℝ ι => fderiv ℝ (fderiv ℝ (H p.1)) p.2) :=
    (hc2.comp hmap).congr (fun p => by rw [hdef]; rfl)
  have hC2 (r : ℝ) : ContDiff ℝ 2 (H r) := by
    rw [hdef]
    exact (feynmanKac_spatial_derivatives_provider μ ℱ T D hB (τ r).val (τ r).property 0 0 0).2.1
  have hLap : Continuous (fun p : ℝ × EuclideanSpace ℝ ι => Laplacian.laplacian (H p.1) p.2) := by
    simp_rw [laplacian_euclidean_formula]
    apply continuous_finsetSum
    intro i _
    exact hDD.clm_apply continuous_const |>.clm_apply continuous_const
  let G := fun (r : ℝ) (x : EuclideanSpace ℝ ι) =>
    (1 / 2 : ℝ) * Laplacian.laplacian (H r) x + D.potential x * H r x
  have hG : Continuous (fun p : ℝ × EuclideanSpace ℝ ι => G p.1 p.2) :=
    (continuous_const.mul hLap).add ((D.potential.continuous.comp continuous_snd).mul hH)
  have hinit (x) : H 0 x = Real.exp (D.terminalLog x) := by
    calc
      _ = (feynmanKac μ D 0 x).toReal := by convert! heq 0 T.val_nonneg x using 1
      _ = Real.exp (D.terminalLog x) := feynmanKac_initial_value D hB x
  refine ⟨fun q hq x => ⟨(feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).2.2.1,
    (feynmanKac_integrable_pos_provider μ ℱ T D hB q hq x).2.2.2.1⟩,
    H, heq, ⟨hH.continuousOn, fun q _ => hC2 q, hD.continuousOn, hDD.continuousOn,
      hG.continuousOn, ?_⟩, hinit⟩
  intro q hq x
  obtain ⟨C, a, hC, ha, hg⟩ := feynmanKac_norm_growth D hB
  let N := fun r z => ‖H r z‖ + ‖fderiv ℝ (H r) z‖ + ‖fderiv ℝ (fderiv ℝ (H r)) z‖
  have hN (r : ℝ) (z) : N r z ≤ C * Real.exp (a * ‖z‖) := by
    simpa only [N, hdef, Real.norm_eq_abs] using hg (τ r).val (τ r).property z
  let A : ℝ := (1 / 2 : ℝ) * Fintype.card ι
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hGb (r : ℝ) (z) : ‖G r z‖ ≤ (A + D.derivativeBound) * C * Real.exp (a * ‖z‖) := by
    have hnf : ‖H r z‖ ≤ N r z := by
      dsimp only [N]
      linarith only [norm_nonneg (fderiv ℝ (H r) z), norm_nonneg (fderiv ℝ (fderiv ℝ (H r)) z)]
    have hnh : ‖fderiv ℝ (fderiv ℝ (H r)) z‖ ≤ N r z := by
      dsimp only [N]
      linarith only [norm_nonneg (H r z), norm_nonneg (fderiv ℝ (H r) z)]
    have hlap : ‖(1 / 2 : ℝ) * Laplacian.laplacian (H r) z‖ ≤ A * N r z := by
      rw [laplacian_euclidean_formula, norm_mul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (FeynmanKacRegularityAux.norm_euclidean_trace_le _) (by
        norm_num)).trans
        (by simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_left hnh hA)
    have hpot : ‖D.potential z * H r z‖ ≤ D.derivativeBound * N r z := by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul (D.potential_bound z) hnf (norm_nonneg _) D.derivativeBound.val_nonneg
    calc
      _ ≤ (A + D.derivativeBound) * N r z :=
        (norm_add_le _ _).trans ((add_le_add hlap hpot).trans_eq (by ring))
      _ ≤ (A + D.derivativeBound) * (C * Real.exp (a * ‖z‖)) :=
        mul_le_mul_of_nonneg_left (hN r z) (add_nonneg hA D.derivativeBound.val_nonneg)
      _ = _ := by ring
  -- A common envelope makes the weighted generator continuous in both times.
  have hweighted := FeynmanKacRegularityAux.continuous_weighted_brownian_expectation
    hB D.potential D.derivativeBound D.derivativeBound.val_nonneg D.potential_bound
    (fun p : ℝ × EuclideanSpace ℝ ι => G p.1 p.2) hG
    ((A + D.derivativeBound) * C) a (by positivity) ha hGb
  let K := fun p : ℝ × ℝ => ∫ w,
    Real.exp (∫ u : Iic (τ p.2).val, D.potential (x + brownianVectorEval u.val w)
      ∂occupationTimeMeasure (τ p.2).val) * G p.1 (x + brownianVectorEval (τ p.2).val w) ∂μ
  have hK : Continuous K := hweighted.2.2.comp
    ((continuous_fst.prodMk (hτ.comp continuous_snd)).prodMk continuous_const)
  have hK0 : K (q, 0) = G q x := by
    have ht0 : (τ 0).val = 0 := by
      dsimp only [τ]
      rw [Real.toNNReal_zero, min_eq_left (show (0 : ℝ≥0) ≤ T from hT.le)]
    dsimp only [K]
    rw [ht0]
    simp only [OccupationExponential.occupationTimeMeasure_zero, integral_zero_measure,
      Real.exp_zero, one_mul]
    calc
      _ = ∫ _w, G q x ∂μ := integral_congr_ae (by
        filter_upwards [hB.zero] with w hw
        rw [hw, add_zero])
      _ = _ := by rw [integral_const, probReal_univ, one_smul]
  have hinc (r : ℝ) (hr : r ∈ Icc 0 (T : ℝ)) (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) (hrt : r ≤ t) :
      IntervalIntegrable (fun v => K (r, v)) volume 0 (t - r) ∧
      H t x - H r x = ∫ v in (0 : ℝ)..(t - r), K (r, v) := by
    let s := (t - r).toNNReal
    have hsr : (s : ℝ) = t - r := Real.coe_toNNReal _ (sub_nonneg.mpr hrt)
    have hrr : (r.toNNReal : ℝ) = r := Real.coe_toNNReal _ hr.1
    have htr : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
    have hrT : r.toNNReal ≤ T := by change (r.toNNReal : ℝ) ≤ T; rw [hrr]; exact hr.2
    have htT : t.toNNReal ≤ T := by change (t.toNNReal : ℝ) ≤ T; rw [htr]; exact ht.2
    have hsum : s + r.toNNReal = t.toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_add, hsr, hrr, htr]
      ring
    have hsumT : s + r.toNNReal ≤ T := hsum.le.trans htT
    have hsT : s ≤ T := (le_add_of_nonneg_right r.toNNReal.val_nonneg).trans hsumT
    have hfq (y) : (feynmanKac μ D r.toNNReal y).toReal = H r y := by
      have he := heq r.toNNReal hrT y
      rw [hrr] at he
      exact he.symm
    -- Markov splitting freezes the spatial section at the base time r.
    obtain ⟨_, _, _, _, hmarkov⟩ := feynmanKac_markov_provider μ ℱ T D hB s r.toNNReal hsumT x
    rw [hsum, ← heq t.toNNReal htT x, htr] at hmarkov
    simp only [hfq] at hmarkov
    -- Weighted Itô expresses its increment; the L² gradient bound removes the stochastic term.
    have hi := FeynmanKacRegularityAux.brownian_weighted_spatial_ito hB D.potential
      D.derivativeBound D.derivativeBound.val_nonneg D.potential_bound (H r) (hC2 r)
      C a hC.le ha (hN r) x s hsT
    have hKu (u : Iic s) : K (r, (u.val : ℝ)) = ∫ w,
        Real.exp (∫ v : Iic u.val, D.potential (x + brownianVectorEval v.val w)
          ∂occupationTimeMeasure u.val) *
          ((1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (H r)) (x + brownianVectorEval u.val w)
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) +
        Real.exp (∫ v : Iic u.val, D.potential (x + brownianVectorEval v.val w)
          ∂occupationTimeMeasure u.val) *
          (D.potential (x + brownianVectorEval u.val w) * H r (x +
              brownianVectorEval u.val w)) ∂μ := by
      have htu : (τ (u.val : ℝ)).val = u.val := by
        dsimp only [τ]
        rw [Real.toNNReal_coe]
        exact min_eq_left (u.property.trans hsT)
      dsimp only [K]
      rw [htu]
      apply integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only [G]
      rw [laplacian_euclidean_formula]
      ring
    have he : H t x - H r x = ∫ u : Iic s, K (r, (u.val : ℝ)) ∂occupationTimeMeasure s := by
      rw [hmarkov]
      exact hi.2.2.2.2.trans (integral_congr_ae (Filter.Eventually.of_forall fun u => (hKu u).symm))
    have hKr : Continuous (fun v : ℝ => K (r, v)) := hK.comp (continuous_const.prodMk continuous_id)
    refine ⟨hKr.intervalIntegrable _ _, ?_⟩
    rw [he, (FeynmanKacRegularityAux.occupation_integral_eq_interval _ hKr s).2.2, hsr]
  -- Positive increments and the same identity at q-h give both one-sided endpoints.
  exact (FeynmanKacRegularityAux.hasDerivWithinAt_of_increment_integral
    (T : ℝ) (fun r => H r x) K hK hinc q hq).congr_deriv hK0

private theorem gradient_log_formula {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 2 f) (hpos : ∀ x, 0 < f x)
    (x : EuclideanSpace ℝ ι) :
    gradient (fun y => Real.log (f y)) x = (f x)⁻¹ • gradient f x := by
  classical
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact (FeynmanKacRegularityAux.log_spatial_jets f hf hpos).2.1 x

private theorem logarithmic_generator_formula {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 2 f) (hpos : ∀ x, 0 < f x)
    (x : EuclideanSpace ℝ ι) (v : ℝ) :
    (1 / 2 : ℝ) * Laplacian.laplacian (fun y => Real.log (f y)) x +
      (1 / 2 : ℝ) * ‖gradient (fun y => Real.log (f y)) x‖ ^ 2 + v =
      (f x)⁻¹ * ((1 / 2 : ℝ) * Laplacian.laplacian f x + v * f x) := by
  classical
  have hs : (∑ i, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) = ‖gradient f x‖ ^ 2 := by
    have ht := (EuclideanSpace.basisFun ι ℝ).sum_sq_inner_left (gradient f x)
    simpa only [EuclideanSpace.basisFun_apply, inner_gradient_left] using ht
  have hlap : Laplacian.laplacian (fun y => Real.log (f y)) x =
      (-(f x ^ 2)⁻¹) * ‖gradient f x‖ ^ 2 + (f x)⁻¹ * Laplacian.laplacian f x := by
    rw [laplacian_euclidean_formula]
    simp only [(FeynmanKacRegularityAux.log_spatial_jets f hf hpos).2.2 x,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp only [← sq]
    rw [hs, ← laplacian_euclidean_formula]
  rw [hlap, gradient_log_formula f hf hpos, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [(hpos x).ne']
  ring

/-- The logarithm of the positive literal expectation has the expected
logarithmic gradient and semilinear PDE, including one-sided time endpoints.
This gives the drift used in [BI-4.5] without any stochastic-integral objects. -/
theorem feynmanKac_log_pde_closed_slab_provider {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure (ι → C(ℝ≥0, ℝ)))
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))))
    (T : ℝ≥0) (hT : 0 < T) (D : SmoothFeynmanKacData ι)
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) μ) :
    (∀ q : ℝ≥0, q ≤ T → ∀ x, 0 < feynmanKac μ D q x ∧ feynmanKac μ D q x ≠ ∞) ∧
    ∃ L : ℝ → EuclideanSpace ℝ ι → ℝ,
      (∀ q : ℝ≥0, q ≤ T → ∀ x, L q x = Real.log (feynmanKac μ D q x).toReal) ∧
      IsC12OnClosedSlab T L (fun q x =>
        (1 / 2 : ℝ) * Laplacian.laplacian (L q) x +
          (1 / 2 : ℝ) * ‖gradient (L q) x‖ ^ 2 + D.potential x) ∧
      (∀ q : ℝ≥0, q ≤ T → ∀ x,
        gradient (L q) x =
          ((feynmanKac μ D q x).toReal)⁻¹ •
            gradient (fun y => (feynmanKac μ D q y).toReal) x) ∧
      (∀ x, L 0 x = D.terminalLog x) := by
  -- Use positivity and closed-slab regularity of the original expectation.
  obtain ⟨hpos, H, heq, hreg, hinit⟩ := feynmanKac_pde_closed_slab_provider μ ℱ T hT D hB
  obtain ⟨hH, hC2, hD, hDD, htime, hderiv⟩ := hreg
  let S : Set (ℝ × EuclideanSpace ℝ ι) := Icc 0 (T : ℝ) ×ˢ univ
  let L := fun q x => Real.log (H q x)
  have hpositive (q : ℝ) (hq : q ∈ Icc 0 (T : ℝ)) (x) : 0 < H q x := by
    have hcoe : (q.toNNReal : ℝ) = q := Real.coe_toNNReal q hq.1
    have hqT : q.toNNReal ≤ T := by change (q.toNNReal : ℝ) ≤ T; rw [hcoe]; exact hq.2
    rw [← hcoe, heq q.toNNReal hqT x]
    exact ENNReal.toReal_pos (hpos q.toNNReal hqT x).1.ne' (hpos q.toNNReal hqT x).2
  have hne (p : ℝ × EuclideanSpace ℝ ι) (hp : p ∈ S) : H p.1 p.2 ≠ 0 :=
    (hpositive p.1 hp.1 p.2).ne'
  have hjets (q : ℝ) (hq : q ∈ Icc 0 (T : ℝ)) :=
    FeynmanKacRegularityAux.log_spatial_jets (H q) (hC2 q hq) (hpositive q hq)
  -- The logarithmic spatial jet formulas give joint derivative continuity.
  have hInv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι => (H p.1 p.2)⁻¹) S := hH.inv₀ hne
  have hInvSq : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι => -(H p.1 p.2 ^ 2)⁻¹) S :=
    ((hH.pow 2).inv₀ (fun p hp => pow_ne_zero 2 (hne p hp))).neg
  have hprod : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι =>
      (fderiv ℝ (H p.1) p.2).smulRight (fderiv ℝ (H p.1) p.2)) S :=
    (((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (EuclideanSpace ℝ ι)
      (EuclideanSpace ℝ ι →L[ℝ] ℝ)).continuous.comp_continuousOn hD).clm_apply hD)
  have hDL : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι => fderiv ℝ (L p.1) p.2) S :=
    (hInv.smul hD).congr (fun p hp => (hjets p.1 hp.1).2.1 p.2)
  have hDDL : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι => fderiv ℝ (fderiv ℝ (L p.1)) p.2) S :=
    ((hInvSq.smul hprod).add (hInv.smul hDD)).congr
      (fun p hp => (hjets p.1 hp.1).2.2 p.2)
  -- The logarithmic generator identity supplies the time derivative.
  have hgen (q : ℝ) (hq : q ∈ Icc 0 (T : ℝ)) (x) :
      (1 / 2 : ℝ) * Laplacian.laplacian (L q) x +
        (1 / 2 : ℝ) * ‖gradient (L q) x‖ ^ 2 + D.potential x =
      (H q x)⁻¹ * ((1 / 2 : ℝ) * Laplacian.laplacian (H q) x + D.potential x * H q x) :=
    logarithmic_generator_formula (H q) (hC2 q hq) (hpositive q hq) x (D.potential x)
  have htimeL : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ ι =>
      (1 / 2 : ℝ) * Laplacian.laplacian (L p.1) p.2 +
        (1 / 2 : ℝ) * ‖gradient (L p.1) p.2‖ ^ 2 + D.potential p.2) S :=
    (hInv.mul htime).congr (fun p hp => hgen p.1 hp.1 p.2)
  refine ⟨hpos, L, fun q hq x => congrArg Real.log (heq q hq x),
    ⟨hH.log hne, fun q hq => (hjets q hq).1, hDL, hDDL, htimeL, ?_⟩, ?_, ?_⟩
  · intro q hq x
    have hd := (hderiv q hq x).log (hpositive q hq x).ne'
    apply hd.congr_deriv
    rw [div_eq_inv_mul]
    exact (hgen q hq x).symm
  · intro q hq x
    have hqr : (q : ℝ) ∈ Icc 0 (T : ℝ) := ⟨q.val_nonneg, hq⟩
    change gradient (fun y => Real.log (H q y)) x = _
    rw [gradient_log_formula (H q) (hC2 q hqr) (hpositive q hqr)]
    have hf : H q = fun y => (feynmanKac μ D q y).toReal := funext (heq q hq)
    rw [hf]
  · intro x
    change Real.log (H 0 x) = _
    rw [hinit, Real.log_exp]

end PathLaws
