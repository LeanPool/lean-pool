/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.PathCalculus
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.ExplicitDensityAux

/-!
# Brownian endpoint laws, potential coordinates and weighted averaging

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A Brownian endpoint has its centered covariance-time Gaussian law;
this identifies the heat laws in [BI-4.6]. -/
theorem brownian_eval_hasLaw {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (u : Iic T) :
    HasLaw (B u) (multivariateGaussian 0 ((u.val : ℝ) • (1 : Matrix ι ι ℝ))) P := by
  have h := hB.hasLaw_sub ⟨0, T.val_nonneg⟩ u (show (0 : ℝ≥0) ≤ u.val from zero_le)
  simp only [NNReal.coe_zero, sub_zero] at h
  apply h.congr
  filter_upwards [hB.zero] with ω hω
  simp only [hω, sub_zero]

/-- A continuous family with exponential spatial growth is integrable both
at every Brownian time and jointly in time and probability. Its averaged
time sections are integrable as well; [BI-4.6]. -/
theorem integrable_brownian_family {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    (F : Iic T × EuclideanSpace ℝ ι → ℝ) (hF : Continuous F)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : ∀ u z, ‖F (u, z)‖ ≤ C * Real.exp (a * ‖z‖)) (x : EuclideanSpace ℝ ι) :
    (∀ u : Iic T, Integrable (fun w => F (u, x + brownianVectorEval u.val w)) P) ∧
    Integrable (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) => F (p.1, x + brownianVectorEval p.1.val p.2))
      ((occupationTimeMeasure T).prod P) ∧
    Integrable (fun u : Iic T => ∫ w, F (u, x + brownianVectorEval u.val w) ∂P)
      (occupationTimeMeasure T) := by
  let := hB.probability
  have hv : Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => brownianVectorEval p.1 p.2) :=
    continuous_brownianVectorEval
  -- Dominate every time section by one integrable Brownian prefix envelope.
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖vectorPathOn T w‖
  let L := fun w => (C * Real.exp (a * ‖x‖)) * Real.exp (a * R w)
  have hLi : Integrable L P := (exp_prefix_norm_integrable hB a ha).const_mul _
  have hbound (u : Iic T) (w) : ‖F (u, x + brownianVectorEval u.val w)‖ ≤ L w := by
    have hn : ‖x + brownianVectorEval u.val w‖ ≤ ‖x‖ + R w :=
      (norm_add_le _ _).trans (add_le_add_right ((vectorPathOn T w).norm_coe_le_norm u) ‖x‖)
    calc
      _ ≤ C * Real.exp (a * ‖x + brownianVectorEval u.val w‖) := hb _ _
      _ ≤ C * Real.exp (a * (‖x‖ + R w)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)) hC
      _ = L w := by dsimp only [L]; rw [mul_add, Real.exp_add, mul_assoc]
  have hmap : Continuous (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) =>
      (p.1, x + brownianVectorEval p.1.val p.2)) :=
    continuous_fst.prodMk (continuous_const.add (hv.comp (continuous_fst.subtypeVal.prodMk
      continuous_snd)))
  have hc := hF.comp hmap
  -- Integrate the envelope on the product space and use Fubini.
  have hi := (hLi.comp_snd (occupationTimeMeasure T)).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => hbound p.1 p.2)
  refine ⟨fun u => hLi.mono' ?_ (Filter.Eventually.of_forall fun w => hbound u w), hi,
    hi.integral_prod_left⟩
  exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

end PathLaws.FeynmanKacRegularityAux

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- A fixed linear spatial substitution preserves the closed-horizon Itô class. This permits the
extra finite-variation potential coordinate in
[BI-4.5] without requiring any additional spatial smoothness. -/
noncomputable def C12Function.compLinear {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ≥0} (F :
  C12Function ι T) (P : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι) : C12Function κ T := by
  let M : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ κ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) ℝ).flip P
  have hfirst (u : Iic T) (z : EuclideanSpace ℝ κ) : fderiv ℝ (fun y => F.toFun (u.val : ℝ) (P y)) z
    = M (fderiv ℝ (F.toFun (u.val : ℝ)) (P z)) :=
    ((F.spatialC2.1 u).differentiable (by norm_num) (P z)).hasFDerivAt.comp z P.hasFDerivAt
      |>.fderiv
  have hsecond (u : Iic T) (z : EuclideanSpace ℝ κ) : fderiv ℝ (fderiv ℝ (fun y => F.toFun
      (u.val : ℝ)
    (P y))) z = M.comp ((fderiv ℝ (fderiv ℝ (F.toFun (u.val : ℝ))) (P z)).comp P) := by
    have he := funext (hfirst u)
    rw [he]
    have hd := (((F.spatialC2.1 u).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
      (P z)).hasFDerivAt.comp z P.hasFDerivAt
    exact (M.hasFDerivAt.comp z hd).fderiv
  have hp : Continuous (fun z : Iic T × EuclideanSpace ℝ κ => (z.1, P z.2)) := continuous_fst.prodMk
    (P.continuous.comp continuous_snd)
  refine {
    toFun := fun t z => F.toFun t (P z)
    timeDeriv := fun t z => F.timeDeriv t (P z)
    spatialC2 := ⟨fun u => (F.spatialC2.1 u).comp P.contDiff, ?_⟩
    continuous := F.continuous.comp hp
    continuous_gradient := ?_
    continuous_timeDeriv := F.continuous_timeDeriv.comp hp
    hasDerivWithinAt := fun u z => F.hasDerivWithinAt u (P z) }
  · simp_rw [hsecond]
    exact continuous_const.clm_comp ((F.spatialC2.2.comp hp).clm_comp continuous_const)
  · simp_rw [hfirst]
    exact M.continuous.comp (F.continuous_gradient.comp hp)
/-- The differential after a linear spatial substitution is the ordinary chain rule, used for the
density test in [BI-4.5]. -/
theorem C12Function.compLinear_gradient {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ≥0} (F :
  C12Function ι T) (P : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (u : Iic T) (z v : EuclideanSpace ℝ κ) : (F.compLinear P).gradient u z v = F.gradient u (P z) (P
      v) := by
  change fderiv ℝ (fun y => F.toFun (u.val : ℝ) (P y)) z v = _
  exact congrArg (fun A : EuclideanSpace ℝ κ →L[ℝ] ℝ => A v) (((F.spatialC2.1 u).differentiable (by
    norm_num) (P z)).hasFDerivAt.comp z P.hasFDerivAt).fderiv
/-- Forget the extra potential coordinate while retaining all Brownian coordinates, in the lifted
Itô calculation of [BI-4.5]. -/
noncomputable def brownianPotentialProjection {ι : Type*} : EuclideanSpace ℝ (Option ι)
  →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Option ι => ℝ) (some i))
/-- Projection evaluates exactly at the original Brownian coordinate; this is the coordinate
identification in [BI-4.5]. -/
theorem brownianPotentialProjection_apply {ι : Type*} (z : EuclideanSpace ℝ (Option ι))
  (i : ι) : brownianPotentialProjection z i = z (some i) := rfl
private theorem contDiff_exp_eval {ι : Type*} [Fintype ι] (i : ι) :
    ContDiff ℝ 2 (fun z : EuclideanSpace ℝ ι => Real.exp (z i)) := by
  let coordinate : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
  exact Real.contDiff_exp.comp coordinate.contDiff

/-- Multiply a smooth time-dependent test by the exponential of an extra finite-variation
coordinate. This is the density test of [BI-4.5]. -/
noncomputable def C12Function.withPotentialCoordinate {ι : Type*} [Fintype ι] {T : ℝ≥0} (F :
  C12Function ι T) : C12Function (Option ι) T := (F.compLinear brownianPotentialProjection).mul
    (C12Function.ofSpatial T (fun z : EuclideanSpace ℝ (Option ι) => Real.exp (z none)) (by
      exact contDiff_exp_eval (none : Option ι)))
/-- The lifted test is the literal potential exponential times the partition test, as used in
[BI-4.5]. -/
theorem C12Function.withPotentialCoordinate_apply {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function
  ι T) (t : ℝ) (z : EuclideanSpace ℝ (Option ι)) : F.withPotentialCoordinate.toFun t z =
      F.toFun t (brownianPotentialProjection z) * Real.exp (z none) := rfl
/-- The completed Brownian integral depends only on its driving coordinate. This identifies the
original integrals after adjoining the potential coordinate in [BI-4.5]. -/
theorem brownianIntegralL2_coordinate_congr {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {b : Matrix κ κ ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {C : Iic T → Ω
      → EuclideanSpace ℝ κ} (hB : IsBrownianVectorOn ℱ a T B P) (hC : IsBrownianVectorOn ℱ b T C P)
    (i : ι) (j : κ) (heq : ∀ u w, B u w i = C u w j) (u : Iic T) :
    brownianIntegralL2 hB i u = brownianIntegralL2 hC j u := by
  -- On elementary inputs the two clipped sums agree term by term.
  apply (brownianIntegralL2_characterization_provider hC j u _).mpr
  intro H f hf
  have hs : H.brownianSum B i u = H.brownianSum C j u := by
    funext w
    dsimp only [PredictableElementary.brownianSum]
    simp_rw [heq]
  exact (brownianIntegralL2_characterization_provider hB i u _).mp rfl H f hf |>.trans
    (Filter.Eventually.of_forall fun w => congrFun hs w)
/-- Continuous integral versions transfer along an identical driving coordinate. This keeps the same
filtration and input in [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.coordinate_congr {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {b : Matrix κ κ ℝ} {B : Iic
      T → Ω → EuclideanSpace ℝ ι} {C : Iic T → Ω → EuclideanSpace ℝ κ}
    {hB : IsBrownianVectorOn ℱ a T B P} (hC : IsBrownianVectorOn ℱ b T C P) {i : ι} (j : κ) (heq : ∀
      u w, B u w i = C u w j) {f : elementaryIntegralDomain ℱ T P} {I : Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) :
    IsContinuousBrownianIntegral hC j f I := by
  refine ⟨hI.1, hI.2.1, ?_⟩
  intro u
  rw [← brownianIntegralL2_coordinate_congr hB hC i j heq u]
  exact hI.2.2 u
/-- The inclusion of Brownian coordinates with an additional zero coordinate, used to represent
accumulated potential in [BI-4.5]. -/
def brownianPotentialEmbeddingMatrix {ι : Type*} [DecidableEq ι] : Matrix (Option ι) ι ℝ := fun j i
  => match j with
    | none => 0
    | some k => if k = i then 1 else 0
/-- Adjoining a zero coordinate preserves the Brownian law, with the singular covariance supplied by
the linear image theorem; [BI-4.5]. -/
theorem IsBrownianVectorOn.withPotentialCoordinate {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype
  ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} (hB : IsBrownianVectorOn ℱ a T B P) :
    IsBrownianVectorOn ℱ (brownianPotentialEmbeddingMatrix * a *
      brownianPotentialEmbeddingMatrix.transpose) T
      (fun u w => WithLp.toLp 2 (fun j : Option ι => j.elim 0 (fun i => B u w i))) P := by
  have he (u : Iic T) (w : Ω) : brownianPotentialEmbeddingMatrix.mulVec (fun i => B u w i) = fun j :
    Option ι => j.elim 0 (fun i => B u w i) := by
    funext j
    cases j with
    | none => simp [brownianPotentialEmbeddingMatrix, Matrix.mulVec, dotProduct]
    | some i => simp [brownianPotentialEmbeddingMatrix, Matrix.mulVec, dotProduct]
  simpa only [he] using hB.linear_image_provider brownianPotentialEmbeddingMatrix
/-- The extra potential coordinate has zero covariance with every coordinate; the original
covariance block is unchanged, as required by [BI-4.5]. -/
theorem brownianPotentialEmbeddingMatrix_covariance {ι : Type*} [Fintype ι] [DecidableEq ι] (a :
  Matrix ι ι ℝ) (j k : Option ι) :
    (brownianPotentialEmbeddingMatrix * a * brownianPotentialEmbeddingMatrix.transpose : Matrix
      (Option ι) (Option ι) ℝ) j k = match j, k with
      | some i, some l => a i l
      | _, _ => 0 := by
  cases j <;> cases k <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, brownianPotentialEmbeddingMatrix]
/-- The lifted density test has the expected two product-rule terms; the extra coordinate
contributes the potential exponential in [BI-4.5]. -/
theorem C12Function.withPotentialCoordinate_gradient {ι : Type*} [Fintype ι] {T : ℝ≥0} (F :
  C12Function ι T) (u : Iic T) (z v : EuclideanSpace ℝ (Option ι)) :
    F.withPotentialCoordinate.gradient u z v = F.toFun (u.val : ℝ) (brownianPotentialProjection z) *
      Real.exp (z none) * v none +
        Real.exp (z none) * F.gradient u (brownianPotentialProjection z)
          (brownianPotentialProjection v) := by
  have he : fderiv ℝ (fun y : EuclideanSpace ℝ (Option ι) => Real.exp (y none)) z = Real.exp (z
    none) • PiLp.proj 2 (fun _ : Option ι => ℝ) none :=
    (PiLp.proj 2 (fun _ : Option ι => ℝ) none).hasFDerivAt.exp.fderiv
  unfold C12Function.withPotentialCoordinate
  rw [C12Function.mul_gradient]
  simp only [C12Function.productGradient, add_apply, smul_apply, smul_eq_mul]
  rw [C12Function.compLinear_gradient]
  change F.toFun (u.val : ℝ) (brownianPotentialProjection z) * fderiv ℝ (fun y : EuclideanSpace ℝ
    (Option ι) => Real.exp (y none)) z v +
      Real.exp (z none) * F.gradient u (brownianPotentialProjection z) (brownianPotentialProjection
        v) = _
  rw [he]
  change F.toFun (u.val : ℝ) (brownianPotentialProjection z) * (Real.exp (z none) * v none) + _ = _
  ring
/-- Brownian coordinate directions survive projection unchanged in the lifted density calculation of
[BI-4.5]. -/
theorem brownianPotentialProjection_single_some {ι : Type*} [DecidableEq ι] (i : ι) :
  brownianPotentialProjection (EuclideanSpace.single (some i) (1 : ℝ)) =
      EuclideanSpace.single i 1 := by
  ext j
  simp only [brownianPotentialProjection_apply, PiLp.single_apply, Option.some.injEq]
/-- The extra coordinate has no Brownian spatial component, as used in the finite-variation part of
[BI-4.5]. -/
theorem brownianPotentialProjection_single_none {ι : Type*} [DecidableEq ι] :
  brownianPotentialProjection (EuclideanSpace.single (none : Option ι) (1 : ℝ)) = 0 := by
  ext j
  simp only [brownianPotentialProjection_apply, PiLp.single_apply, reduceCtorEq, ite_false,
    PiLp.zero_apply]
/-- The second differential after linear spatial substitution is the bilinear chain rule used in the
lifted density generator of [BI-4.5]. -/
theorem C12Function.compLinear_hessian {ι κ : Type*} [Fintype ι] [Fintype κ] {T : ℝ≥0} (F :
  C12Function ι T) (P : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι)
    (u : Iic T) (z v w : EuclideanSpace ℝ κ) :
    fderiv ℝ (fderiv ℝ ((F.compLinear P).toFun (u.val : ℝ))) z v w =
        fderiv ℝ (fderiv ℝ (F.toFun (u.val
      : ℝ))) (P z) (P v) (P w) := by
  let M : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ κ →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ κ) (EuclideanSpace ℝ ι) ℝ).flip P
  have he : fderiv ℝ ((F.compLinear P).toFun (u.val : ℝ)) =
      fun y => M (fderiv ℝ (F.toFun (u.val : ℝ))
    (P y)) := by
    funext y
    exact ((F.spatialC2.1 u).differentiable (by norm_num) (P y)).hasFDerivAt.comp y P.hasFDerivAt
      |>.fderiv
  rw [he]
  have hd := (((F.spatialC2.1 u).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
    (P z)).hasFDerivAt.comp z P.hasFDerivAt
  exact congrArg (fun A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ κ →L[ℝ] ℝ => A v w)
    (M.hasFDerivAt.comp z hd).fderiv
private theorem exp_coordinate_hessian {ι : Type*} [Finite ι] (z : EuclideanSpace ℝ (Option ι)) :
  fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Option ι) => Real.exp (y none))) z =
      (Real.exp (z none) • PiLp.proj 2 (fun _ : Option ι => ℝ) none).smulRight (PiLp.proj 2 (fun _ :
        Option ι => ℝ) none) := by
  let _ := Fintype.ofFinite ι
  let l : EuclideanSpace ℝ (Option ι) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Option ι => ℝ) none
  have he : fderiv ℝ (fun y : EuclideanSpace ℝ (Option ι) => Real.exp (y none)) = fun y => Real.exp
    (y none) • l :=
    funext fun y => l.hasFDerivAt.exp.fderiv
  rw [he]
  exact (l.hasFDerivAt.exp.smul_const l).fderiv
/-- Along the Brownian spatial directions, the extra potential exponential factors out of the
Hessian. This is the second-order calculation in the density Itô formula of [BI-4.5]. -/
theorem C12Function.withPotentialCoordinate_hessian_some {ι : Type*} [Fintype ι] [DecidableEq ι] {T
  : ℝ≥0} (F : C12Function ι T) (u : Iic T) (z : EuclideanSpace ℝ (Option ι)) (i j : ι) :
    fderiv ℝ (fderiv ℝ (F.withPotentialCoordinate.toFun (u.val : ℝ))) z (EuclideanSpace.single (some
      i) 1) (EuclideanSpace.single (some j) 1) =
      Real.exp (z none) * fderiv ℝ (fderiv ℝ (F.toFun (u.val : ℝ))) (brownianPotentialProjection z)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  let G := F.compLinear brownianPotentialProjection
  let E := fun y : EuclideanSpace ℝ (Option ι) => Real.exp (y none)
  have he : fderiv ℝ E z = Real.exp (z none) • PiLp.proj 2 (fun _ : Option ι => ℝ) none
    := (PiLp.proj 2 (fun _ : Option ι => ℝ) none).hasFDerivAt.exp.fderiv
  have hee : fderiv ℝ (fderiv ℝ E) z = (Real.exp (z none) • PiLp.proj 2 (fun _ : Option ι => ℝ)
    none).smulRight (PiLp.proj 2 (fun _ : Option ι => ℝ) none) := exp_coordinate_hessian z
  have hc : ContDiff ℝ 2 E := contDiff_exp_eval (none : Option ι)
  change fderiv ℝ (fderiv ℝ (fun y => G.toFun (u.val : ℝ) y * E y)) z _ _ = _
  rw [hessian_mul (G.spatialC2.1 u) hc z]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.smulRight_apply, he, hee,
    PiLp.proj_apply, PiLp.single_apply, reduceCtorEq, ite_false, mul_zero,
    zero_mul, zero_add, add_zero]
  change E z * fderiv ℝ (fderiv ℝ (G.toFun (u.val : ℝ))) z _ _ = _
  rw [C12Function.compLinear_hessian, brownianPotentialProjection_single_some,
    brownianPotentialProjection_single_some]
/-- The singular lifted covariance ignores the potential coordinate, so the generator is multiplied
by its exponential. This is the density PDE cancellation calculation of [BI-4.5]. -/
theorem C12Function.withPotentialCoordinate_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {T :
  ℝ≥0} (F : C12Function ι T) (a : Matrix ι ι ℝ)
    (u : Iic T) (z : EuclideanSpace ℝ (Option ι)) :
    F.withPotentialCoordinate.generator (brownianPotentialEmbeddingMatrix * a *
      brownianPotentialEmbeddingMatrix.transpose) u z =
      F.generator a u (brownianPotentialProjection z) * Real.exp (z none) := by
  change (F.timeDeriv (u.val : ℝ) (brownianPotentialProjection z) * Real.exp (z none) +
      F.toFun (u.val :
    ℝ) (brownianPotentialProjection z) * 0) + (1 / 2 : ℝ) *
      (∑ i, ∑ j, (brownianPotentialEmbeddingMatrix * a * brownianPotentialEmbeddingMatrix.transpose
        : Matrix (Option ι) (Option ι) ℝ) i j *
        fderiv ℝ (fderiv ℝ (F.withPotentialCoordinate.toFun (u.val : ℝ))) z (EuclideanSpace.single i
          1) (EuclideanSpace.single j 1)) = _
  simp_rw [brownianPotentialEmbeddingMatrix_covariance]
  simp only [Fintype.sum_option, zero_mul, Finset.sum_const_zero, zero_add, add_zero, mul_zero]
  simp_rw [C12Function.withPotentialCoordinate_hessian_some]
  simp only [C12Function.generator, spatialHessian]
  simp_rw [mul_left_comm (a _ _) (Real.exp (z none)), ← Finset.mul_sum]
  ring
/-- In each original Brownian direction the lifted density differential is the partition
differential times the potential exponential; [BI-4.5]. -/
theorem C12Function.withPotentialCoordinate_gradient_some {ι : Type*} [Fintype ι] [DecidableEq ι] {T
  : ℝ≥0} (F : C12Function ι T) (u : Iic T) (z : EuclideanSpace ℝ (Option ι)) (i : ι) :
    F.withPotentialCoordinate.gradient u z (EuclideanSpace.single (some i) 1) = Real.exp (z none) *
      F.gradient u (brownianPotentialProjection z) (EuclideanSpace.single i 1) := by
  rw [C12Function.withPotentialCoordinate_gradient, brownianPotentialProjection_single_some]
  simp only [PiLp.single_apply, reduceCtorEq, ite_false, mul_zero, zero_add]
/-- The derivative in the extra finite-variation direction is the lifted test itself. This is the
running-potential term of [BI-4.5]. -/
theorem C12Function.withPotentialCoordinate_gradient_none {ι : Type*} [Fintype ι] [DecidableEq ι] {T
  : ℝ≥0} (F : C12Function ι T) (u : Iic T) (z : EuclideanSpace ℝ (Option ι)) :
    F.withPotentialCoordinate.gradient u z (EuclideanSpace.single none 1) =
      F.withPotentialCoordinate.toFun (u.val : ℝ) z := by
  rw [C12Function.withPotentialCoordinate_gradient, brownianPotentialProjection_single_none]
  simp only [PiLp.single_apply, ite_true, map_zero, mul_zero, add_zero, mul_one,
    C12Function.withPotentialCoordinate_apply]

private theorem hessian_translate {ι : Type*} [Finite ι] (f : EuclideanSpace ℝ ι → ℝ) (x z :
  EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (fun y => f (x + y))) z = fderiv ℝ (fderiv ℝ f) (x + z) := by
  let _ := Fintype.ofFinite ι
  have he : fderiv ℝ (fun y => f (x + y)) = fun y => fderiv ℝ f (x + y) :=
    funext fun y => fderiv_comp_add_left (𝕜 := ℝ) (f := f) (x := y) x
  rw [he]
  exact fderiv_comp_add_left x
/-- Translate the initial spatial point of a closed-horizon Itô test. This records the arbitrary
start in the density formula of [BI-4.5]. -/
def C12Function.translate {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T) (x :
  EuclideanSpace ℝ ι) : C12Function ι T where
  toFun := fun t z => F.toFun t (x + z)
  timeDeriv := fun t z => F.timeDeriv t (x + z)
  spatialC2 := by
    refine ⟨fun u => (F.spatialC2.1 u).comp (contDiff_const.add contDiff_id), ?_⟩
    simp_rw [hessian_translate]
    exact F.spatialC2.2.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  continuous := F.continuous.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  continuous_gradient := by
    simp_rw [fderiv_comp_add_left]
    exact F.continuous_gradient.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  continuous_timeDeriv := F.continuous_timeDeriv.comp (continuous_fst.prodMk (continuous_const.add
    continuous_snd))
  hasDerivWithinAt := fun u z => F.hasDerivWithinAt u (x + z)
/-- Translation shifts the point of evaluation of the differential, without changing its directions;
[BI-4.5]. -/
theorem C12Function.translate_gradient {ι : Type*} [Fintype ι] {T : ℝ≥0} (F : C12Function ι T) (x :
  EuclideanSpace ℝ ι) (u : Iic T) (z : EuclideanSpace ℝ ι) :
    (F.translate x).gradient u z = F.gradient u (x + z) := by
  exact fderiv_comp_add_left x
/-- Translation shifts the point of evaluation of the covariance generator, as used for arbitrary
starts in [BI-4.5]. -/
theorem C12Function.translate_generator {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℝ≥0} (F :
  C12Function ι T)
    (x : EuclideanSpace ℝ ι) (a : Matrix ι ι ℝ) (u : Iic T) (z : EuclideanSpace ℝ ι) : (F.translate
      x).generator a u z = F.generator a u (x + z) := by
  simp only [C12Function.generator, spatialHessian, C12Function.translate, hessian_translate]
/-- A continuous adapted time integral is a continuous finite-variation process in the original
filtration. This supplies the accumulated potential
coordinate for the density Itô calculation in [BI-4.5]. -/
theorem integratedPotential_finiteVariation {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {ℱ :
  Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} (U : Ω → C(Iic T, EuclideanSpace ℝ ι))
    (hU : ∀ u, Measurable[ℱ u.val] (fun w => U w u)) :
    IsContinuousFiniteVariationProcess (fun u w => ∫ v in Iic u, U w v ∂occupationTimeMeasure T) P
      := by
  refine ⟨fun u => (measurable_time_integral_of_continuous_adapted U hU u).mono (ℱ.le u.val) le_rfl,
    ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun w => continuous_time_cumulative_of_integrable (U w) ((U
    w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  · exact Filter.Eventually.of_forall fun w =>
      boundedVariation_time_cumulative_of_integrable (U w)
        ((U w).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
/-- A continuous Brownian integral driven by a zero-variance coordinate vanishes at every time on
one event. This removes the dummy stochastic
coordinate in the density construction of [BI-4.5]. -/
theorem IsContinuousBrownianIntegral.eq_zero_of_covariance_zero {Ω ι : Type*} {mΩ : MeasurableSpace
  Ω} [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB : IsBrownianVectorOn ℱ a T B P} {i :
      ι} {f : elementaryIntegralDomain ℱ T P} {I : Iic T → Ω → ℝ}
    (hI : IsContinuousBrownianIntegral hB i f I) (ha : a i i = 0) :
    ∀ᵐ w ∂P, ∀ u, I u w = 0 := by
  have hz (u : Iic T) : brownianIntegralL2 hB i u f = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [ha, Real.sqrt_zero, zero_mul] using norm_brownianIntegralL2_le_provider hB i u f
  have hzero : IsContinuousBrownianIntegral hB i f (fun _ _ => 0) := by
    refine ⟨fun _ => measurable_const, Filter.Eventually.of_forall fun _ => continuous_const, ?_⟩
    intro u
    rw [hz u]
    exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm
  exact hI.indistinguishable_provider hzero
/-- Local integrals also depend only on the driving coordinate: their stopped continuous integral
witnesses transfer unchanged. This identifies
the original local density integrals in [BI-4.5]. -/
theorem IsLocalBrownianIntegral.coordinate_congr {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype
  ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω} {a : Matrix ι ι ℝ} {b : Matrix κ κ ℝ} {B : Iic
      T → Ω → EuclideanSpace ℝ ι} {C : Iic T → Ω → EuclideanSpace ℝ κ}
    {hB : IsBrownianVectorOn ℱ a T B P} (hC : IsBrownianVectorOn ℱ b T C P) {i : ι} (j : κ) (heq : ∀
      u w, B u w i = C u w j) {H I : Iic T → Ω → ℝ} (hI : IsLocalBrownianIntegral hB i H I) :
    IsLocalBrownianIntegral hC j H I := by
  obtain ⟨ρ, hρ, hmono, htop, hrep⟩ := hI.2.2
  refine ⟨hI.1, hI.2.1, ρ, hρ, hmono, htop, ?_⟩
  intro n
  obtain ⟨f, J, hf, hJ, he⟩ := hrep n
  exact ⟨f, J, hf, hJ.coordinate_congr hC j heq, he⟩
/-- A local integral in the zero-variance coordinate vanishes on one common event, by its stopped
continuous integral witnesses. This removes
the extra stochastic term in the lifted density formula of [BI-4.5]. -/
theorem IsLocalBrownianIntegral.eq_zero_of_covariance_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB : IsBrownianVectorOn ℱ a T B P} {i :
      ι} {H I : Iic T → Ω → ℝ} (hI : IsLocalBrownianIntegral hB i H I) (ha : a i i = 0) :
    ∀ᵐ w ∂P, ∀ u, I u w = 0 := by
  obtain ⟨ρ, _, _, htop, hrep⟩ := hI.2.2
  choose f J _ hJ he using hrep
  have hz (n) := (hJ n).eq_zero_of_covariance_zero ha
  filter_upwards [htop, ae_all_iff.mpr he, ae_all_iff.mpr hz] with w hw he hz
  obtain ⟨n, hn⟩ := hw.exists
  intro u
  have hmin : min u (ρ n w) = u := by
    rw [hn]
    exact min_eq_left u.property
  rw [← hmin, ← he n u, hz n u]
/-- Every continuous local Brownian integral starts at zero, by any one of its stopped integral
witnesses. This fixes the initial constant in the density representation of [BI-4.5]. -/
theorem IsLocalBrownianIntegral.initial_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
  [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {a : Matrix ι ι ℝ} {B : Iic T → Ω → EuclideanSpace ℝ ι} {hB : IsBrownianVectorOn ℱ a T B P} {i :
      ι} {H I : Iic T → Ω → ℝ}
    (hI : IsLocalBrownianIntegral hB i H I) : ∀ᵐ w ∂P, I ⟨0, T.val_nonneg⟩ w = 0 := by
  obtain ⟨ρ, _, _, _, hrep⟩ := hI.2.2
  obtain ⟨f, J, _, hJ, he⟩ := hrep 0
  filter_upwards [he, hJ.memLp_and_zero_provider.2] with w hw hz
  have hmin : min (⟨0, T.val_nonneg⟩ : Iic T) (ρ 0 w) = ⟨0,
      T.val_nonneg⟩ := min_eq_left (bot_le : 0 ≤ (ρ 0 w).val)
  simpa only [hmin] using (hw ⟨0, T.val_nonneg⟩).symm.trans hz

end PathLaws

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Bounded potential gives a uniform bound on its exponential running weight,
with the literal time integrability on every continuous path; [BI-4.5]. -/
theorem exp_potential_integral_le {ι : Type*} [Finite ι]
    (V : C(EuclideanSpace ℝ ι, ℝ)) (b : ℝ) (hb : 0 ≤ b)
    (hV : ∀ z, |V z| ≤ b) (T q : ℝ≥0) (hq : q ≤ T)
    (x : EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)) :
    Integrable (fun u : Iic q => V (x + brownianVectorEval u.val w))
      (occupationTimeMeasure q) ∧
    Real.exp (∫ u : Iic q, V (x + brownianVectorEval u.val w) ∂occupationTimeMeasure q) ≤
      Real.exp ((T : ℝ) * b) := by
  let _ := Fintype.ofFinite ι
  have hc : Continuous (fun u : Iic q => V (x + brownianVectorEval u.val w)) :=
    V.continuous.comp (continuous_const.add
      (continuous_brownianVectorEval.comp (continuous_subtypeVal.prodMk continuous_const)))
  have hi := hc.integrable_of_hasCompactSupport (μ := occupationTimeMeasure q)
    (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, Real.exp_le_exp.mpr ?_⟩
  have he := integral_mono hi (integrable_const b)
    (fun u => (le_abs_self _).trans (hV (x + brownianVectorEval u.val w)))
  rw [integral_const, occupationTimeMeasure_real_univ, smul_eq_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_right (show (q : ℝ) ≤ T from hq) hb)

/-- The running potential is integrable on each continuous path and jointly
continuous in its upper time, spatial start and path, as used in [BI-4.5]. -/
theorem continuous_potential_integral {ι : Type*} [Finite ι]
    (V : C(EuclideanSpace ℝ ι, ℝ)) :
    (∀ (q : ℝ≥0) (x : EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)),
      Integrable (fun u : Iic q => V (x + brownianVectorEval u.val w))
        (occupationTimeMeasure q)) ∧
    Continuous (fun p : ℝ≥0 × (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) =>
      ∫ u : Iic p.1, V (p.2.1 + brownianVectorEval u.val p.2.2)
        ∂occupationTimeMeasure p.1) := by
  let _ := Fintype.ofFinite ι
  let X : (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) → C(ℝ≥0, EuclideanSpace ℝ ι) :=
    fun p => ⟨fun u => p.1 + brownianVectorEval u p.2,
      continuous_const.add (continuous_brownianVectorEval.comp (continuous_id.prodMk
        continuous_const))⟩
  have hX : Continuous (fun p : (EuclideanSpace ℝ ι × (ι → C(ℝ≥0, ℝ))) × ℝ≥0 => X p.1 p.2) :=
    continuous_fst.fst.add (continuous_brownianVectorEval.comp (continuous_snd.prodMk
      continuous_fst.snd))
  refine ⟨?_, continuous_time_integral V V.continuous X hX⟩
  -- Continuity on the compact time carrier gives integrability at the same parameters.
  intro q x w
  exact (time_integral_real_formula V V.continuous (X (x, w)) q).1

/-- The potential-weighted Brownian expectation is jointly continuous in a
parameter, elapsed time and spatial start. The running potential is integrable
on every path, and a common exponential prefix bound gives integrability of
the weighted expectation and dominated convergence; [BI-4.5]. -/
theorem continuous_weighted_brownian_expectation {ι A : Type*}
    [Fintype ι] [DecidableEq ι] [TopologicalSpace A] [FirstCountableTopology A]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))} {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    (V : C(EuclideanSpace ℝ ι, ℝ)) (b : ℝ) (hb : 0 ≤ b) (hV : ∀ z, |V z| ≤ b)
    (F : A × EuclideanSpace ℝ ι → ℝ) (hF : Continuous F)
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hbound : ∀ q z, ‖F (q, z)‖ ≤ C * Real.exp (a * ‖z‖)) :
    (∀ (v : Iic T) (x : EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)),
      Integrable (fun u : Iic v.val => V (x + brownianVectorEval u.val w))
        (occupationTimeMeasure v.val)) ∧
    (∀ (q : A) (v : Iic T) (x : EuclideanSpace ℝ ι), Integrable (fun w =>
      Real.exp (∫ u : Iic v.val, V (x + brownianVectorEval u.val w) ∂occupationTimeMeasure v.val) *
        F (q, x + brownianVectorEval v.val w)) P) ∧
    Continuous (fun p : (A × Iic T) × EuclideanSpace ℝ ι => ∫ w,
      Real.exp (∫ u : Iic p.1.2.val, V (p.2 + brownianVectorEval u.val w)
        ∂occupationTimeMeasure p.1.2.val) * F (p.1.1, p.2 +
            brownianVectorEval p.1.2.val w) ∂P) := by
  have hrun := continuous_potential_integral V
  refine ⟨fun v x w => hrun.1 v.val x w, ?_⟩
  let M := fun (p : (A × Iic T) × EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)) =>
    Real.exp (∫ u : Iic p.1.2.val, V (p.2 + brownianVectorEval u.val w)
      ∂occupationTimeMeasure p.1.2.val) * F (p.1.1, p.2 + brownianVectorEval p.1.2.val w)
  have hm : Continuous (fun p : ((A × Iic T) × EuclideanSpace ℝ ι) × (ι → C(ℝ≥0, ℝ)) => M p.1 p.2)
    :=
    ((hrun.2.comp (continuous_fst.fst.snd.subtypeVal.prodMk
      (continuous_fst.snd.prodMk continuous_snd))).rexp).mul
      (hF.comp (continuous_fst.fst.fst.prodMk (continuous_fst.snd.add
        (continuous_brownianVectorEval.comp (continuous_fst.fst.snd.subtypeVal.prodMk
          continuous_snd)))))
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖vectorPathOn T w‖
  have hdom (x : EuclideanSpace ℝ ι) : ∃ g : (ι → C(ℝ≥0, ℝ)) → ℝ, Integrable g P ∧
      ∀ q y, y ∈ Metric.ball x 1 → ∀ w, ‖M (q, y) w‖ ≤ g w := by
    refine ⟨fun w => (Real.exp ((T : ℝ) * b) * C * Real.exp (a * (‖x‖ + 1))) *
      Real.exp (a * R w), (exp_prefix_norm_integrable hB a ha).const_mul _, ?_⟩
    intro q y hy w
    have hyx : ‖y‖ ≤ ‖x‖ + 1 := by
      have hn := norm_add_le x (y - x)
      rw [add_sub_cancel] at hn
      exact hn.trans (add_le_add_right (Metric.mem_ball.mp hy).le ‖x‖)
    have hn : ‖y + brownianVectorEval q.2.val w‖ ≤ ‖x‖ + 1 + R w :=
      (norm_add_le _ _).trans (add_le_add hyx ((vectorPathOn T w).norm_coe_le_norm q.2))
    dsimp only [M]
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp ((T : ℝ) * b) * (C * Real.exp (a * ‖y + brownianVectorEval q.2.val w‖)) :=
        mul_le_mul (exp_potential_integral_le V b hb hV T q.2.val q.2.property y w).2
          (hbound _ _) (norm_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp ((T : ℝ) * b) * (C * Real.exp (a * (‖x‖ + 1 + R w))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hn ha)) hC) (Real.exp_nonneg _)
      _ = _ := by rw [mul_add, Real.exp_add]; ring
  change (∀ (q : A) (v : Iic T) (x : EuclideanSpace ℝ ι), Integrable (M ((q, v), x)) P) ∧
    Continuous (fun p => ∫ w, M p w ∂P)
  have hmeas (p : (A × Iic T) × EuclideanSpace ℝ ι) : AEStronglyMeasurable (M p) P :=
    (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hcont (w : ι → C(ℝ≥0, ℝ)) : Continuous (fun p => M p w) :=
    hm.comp (continuous_id.prodMk continuous_const)
  constructor
  · intro q v x
    obtain ⟨g, hg, hgb⟩ := hdom x
    exact hg.mono' (hmeas ((q, v), x))
      (Filter.Eventually.of_forall fun w => hgb (q, v) x (Metric.mem_ball_self zero_lt_one) w)
  · exact continuous_integral_of_spatial_local_domination P M
      hmeas hcont hdom

end PathLaws.FeynmanKacRegularityAux
