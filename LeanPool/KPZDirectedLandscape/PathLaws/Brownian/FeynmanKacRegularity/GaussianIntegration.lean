/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.FeynmanKacRegularity.BrownianAveraging
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.HeatKernel.Derivatives

/-!
# Gaussian integration by parts and differentiation of Brownian averages

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

/-- Cache the second derivative operator norm used in Gaussian integration estimates. -/
noncomputable local instance gaussianIntegrationSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The centered Gaussian density has derivative minus the coordinate divided
by its positive variance times the density, as used in [BI-4.6]. -/
theorem hasDerivAt_gaussianPDFReal_centered (v : ℝ≥0) (hv : 0 < v) (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 v) (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
  have h := GaussianAnalysis.hasDerivAt_gaussianPDFReal_space
    (show 0 < (v : ℝ) from hv) x 0
  have hvariance : NNReal.mk (v : ℝ) (show 0 ≤ (v : ℝ) from hv.le) = v := by
    ext
    rfl
  rw [hvariance] at h
  simpa only [sub_zero, neg_div] using h

private theorem integrable_gaussian_density_mul {v : ℝ≥0} (hv : v ≠ 0) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 v)) :
    Integrable (fun x => gaussianPDFReal 0 v x * f x) := by
  rw [gaussianReal_of_var_ne_zero 0 hv] at hf
  have hw := (integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 v) (Filter.Eventually.of_forall fun _ => gaussianPDF_lt_top)).mp hf
  simpa only [toReal_gaussianPDF, smul_eq_mul] using hw

/-- Gaussian integration by parts for a `C¹` real test, with the three
integrability guards needed by the ordinary integration-by-parts theorem.
No boundedness assumption is imposed; [BI-4.6]. -/
theorem gaussian_integral_deriv (v : ℝ≥0) (hv : 0 < v)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hi : Integrable f (gaussianReal 0 v))
    (hdi : Integrable (deriv f) (gaussianReal 0 v))
    (hxi : Integrable (fun x => (x / (v : ℝ)) * f x) (gaussianReal 0 v)) :
    (∫ x, deriv f x ∂gaussianReal 0 v) =
      ∫ x, (x / (v : ℝ)) * f x ∂gaussianReal 0 v := by
  have hwq := integrable_gaussian_density_mul hv.ne' hi
  have hwd := integrable_gaussian_density_mul hv.ne' hdi
  have hwx := integrable_gaussian_density_mul hv.ne' hxi
  have hwn : Integrable (fun x => (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) * f x) := by
    apply hwx.neg.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only [Pi.neg_apply]
    ring
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hasDerivAt_gaussianPDFReal_centered v hv x)
    (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt) hwd hwn hwq
  rw [integral_gaussianReal_eq_integral_smul (μ := 0) (v := v) hv.ne',
    integral_gaussianReal_eq_integral_smul (μ := 0) (v := v) hv.ne']
  change (∫ x, gaussianPDFReal 0 v x * deriv f x) =
    ∫ x, gaussianPDFReal 0 v x * ((x / (v : ℝ)) * f x)
  calc
    _ = -(∫ x, (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) * f x) := hIBP
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      ring

/-- Coordinate Gaussian integration by parts at positive variance, with
integrability of the test, its directional derivative, and the Gaussian
coordinate product. This moves the Duhamel derivative to the heat kernel in
[BI-4.6]. -/
theorem multivariateGaussian_integral_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ℝ≥0) (hv : 0 < v) (f : EuclideanSpace ℝ ι → ℝ) (hf : ContDiff ℝ 1 f) (i : ι)
    (hi : Integrable f (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))))
    (hdi : Integrable (fun z => fderiv ℝ f z (EuclideanSpace.single i 1))
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))))
    (hxi : Integrable (fun z => (z i / (v : ℝ)) * f z)
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)))) :
    (∫ z, fderiv ℝ f z (EuclideanSpace.single i 1)
      ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ∫ z, (z i / (v : ℝ)) * f z ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ)) := by
  classical
  -- Separate the selected Gaussian coordinate from the remaining coordinates.
  let I := {j : ι // j = i}
  let J := {j : ι // j ≠ i}
  let _ : Unique I := ⟨⟨i, rfl⟩, fun j => Subtype.ext j.property⟩
  let _ : Fintype I := Subtype.fintype (fun j : ι => j = i)
  let Q := Measure.pi (fun _ : ι => gaussianReal 0 v)
  let R := Measure.pi (fun _ : J => gaussianReal 0 v)
  let e₀ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = i)
  let e₁ := MeasurableEquiv.prodCongr (MeasurableEquiv.piUnique (fun _ : I => ℝ))
    (MeasurableEquiv.refl (J → ℝ))
  let e : (ι → ℝ) ≃ᵐ ℝ × (J → ℝ) := e₀.trans e₁
  have he₀ := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 v) (fun j => j
    = i)
  have he₁ := (measurePreserving_piUnique (fun _ : I => gaussianReal 0 v)).prod
    (MeasurePreserving.id R)
  have hemp : MeasurePreserving e Q ((gaussianReal 0 v).prod R) := he₁.comp he₀
  have hLp : MeasurePreserving (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) Q
      (multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).measurable, VectorFiltrationAux.map_gaussian_pi v⟩
  have hfull := hLp.comp (MeasurePreserving.symm e hemp)
  have hfirst (y : ι → ℝ) : (e y).1 = y i := rfl
  have hrest (y : ι → ℝ) (j : J) : (e y).2 j = y j.val := rfl
  have hcoord (p : ℝ × (J → ℝ)) : (e.symm p) i = p.1 := by
    simpa only [hfirst] using congrArg Prod.fst (e.apply_symm_apply p)
  have hcoords (p : ℝ × (J → ℝ)) (j : J) : (e.symm p) j.val = p.2 j := by
    simpa only [hrest] using congrFun (congrArg Prod.snd (e.apply_symm_apply p)) j
  let w : (J → ℝ) → EuclideanSpace ℝ ι :=
    fun z => WithLp.toLp 2 (fun j : ι => if hj : j = i then 0 else z ⟨j, hj⟩)
  have hsplit (p : ℝ × (J → ℝ)) :
      WithLp.toLp 2 (e.symm p) = w p.2 + p.1 • EuclideanSpace.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst j
      simpa only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, PiLp.single_apply,
        dite_eq_left, ite_true, smul_eq_mul, mul_one, zero_add] using hcoord p
    · simpa only [w, PiLp.add_apply, PiLp.smul_apply, PiLp.toLp_apply, PiLp.single_apply,
        dite_eq_right hj, ite_eq_right hj, smul_eq_mul, mul_zero, add_zero] using hcoords p ⟨j, hj⟩
  -- Transfer the three integrability assumptions to the product decomposition.
  have hI0 : Integrable (fun p : ℝ × (J → ℝ) => f (w p.2 + p.1 • EuclideanSpace.single i 1))
      ((gaussianReal 0 v).prod R) := by
    convert! hfull.integrable_comp_of_integrable hi using 1
    funext p
    dsimp only [Function.comp_def]
    rw [hsplit]
  have hI1 : Integrable (fun p : ℝ × (J → ℝ) =>
      fderiv ℝ f (w p.2 + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
      ((gaussianReal 0 v).prod R) := by
    convert! hfull.integrable_comp_of_integrable hdi using 1
    funext p
    dsimp only [Function.comp_def]
    rw [hsplit]
  have hI2 : Integrable (fun p : ℝ × (J → ℝ) => (p.1 / (v : ℝ)) * f (w p.2 + p.1 •
    EuclideanSpace.single i 1))
      ((gaussianReal 0 v).prod R) := by
    convert! hfull.integrable_comp_of_integrable hxi using 1
    funext p
    dsimp only [Function.comp_def]
    rw [hsplit, hcoord]
  have hL : (∫ z, fderiv ℝ f z (EuclideanSpace.single i 1)
      ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ∫ p : ℝ × (J → ℝ), fderiv ℝ f (w p.2 + p.1 • EuclideanSpace.single i 1) (EuclideanSpace.single
        i 1)
        ∂(gaussianReal 0 v).prod R := by
    rw [← hfull.hasLaw.integral_comp hdi.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun p => congrArg
      (fun z => fderiv ℝ f z (EuclideanSpace.single i 1)) (hsplit p))
  have hR : (∫ z, (z i / (v : ℝ)) * f z ∂multivariateGaussian 0 ((v : ℝ) • (1 : Matrix ι ι ℝ))) =
      ∫ p : ℝ × (J → ℝ), (p.1 / (v : ℝ)) * f (w p.2 + p.1 • EuclideanSpace.single i 1)
        ∂(gaussianReal 0 v).prod R := by
    rw [← hfull.hasLaw.integral_comp hxi.aestronglyMeasurable]
    apply integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.comp_def, Prod.map_apply]
    rw [hsplit, hcoord]
  rw [hL, hR, integral_prod_symm _ hI1, integral_prod_symm _ hI2]
  -- Apply scalar Gaussian integration by parts in the selected coordinate.
  apply integral_congr_ae
  filter_upwards [hI0.prod_left_ae, hI1.prod_left_ae, hI2.prod_left_ae] with z hz0 hz1 hz2
  let g := fun t : ℝ => f (w z + t • EuclideanSpace.single i 1)
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hd (t : ℝ) : HasDerivAt g
      (fderiv ℝ f (w z + t • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) t := by
    convert! (hf.differentiable one_ne_zero (w z + t • EuclideanSpace.single i
      1)).hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id t).smul_const (EuclideanSpace.single i 1)).const_add (w z)) using 1
    simp only [one_smul]
  have hdint : Integrable (deriv g) (gaussianReal 0 v) := hz1.congr
    (Filter.Eventually.of_forall fun t => (hd t).deriv.symm)
  have he := gaussian_integral_deriv v hv g hg hz0 hdint hz2
  simpa only [funext (fun t => (hd t).deriv)] using he

/-- A spatial derivative passes through a finite time-and-Brownian integral
under a common exponential bound on the function and its first derivative.
The time measure may also be a Dirac measure, covering the free terminal
term in the differentiated Duhamel identity [BI-4.6]. -/
theorem brownian_family_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.val w) P)
    (ν : Measure (Iic T)) [IsFiniteMeasure ν]
    (F : Iic T → EuclideanSpace ℝ ι → ℝ)
    (hcF : Continuous (fun p : Iic T × EuclideanSpace ℝ ι => F p.1 p.2))
    (hdF : ∀ u, ContDiff ℝ 1 (F u))
    (hcD : Continuous (fun p : Iic T × EuclideanSpace ℝ ι => fderiv ℝ (F p.1) p.2))
    (C a : ℝ) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hb : ∀ u z, ‖F u z‖ + ‖fderiv ℝ (F u) z‖ ≤ C * Real.exp (a * ‖z‖))
    (x : EuclideanSpace ℝ ι) :
    Integrable (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) => F p.1 (x + brownianVectorEval p.1.val p.2))
        (ν.prod
      P) ∧
    Integrable (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) => fderiv ℝ (F p.1) (x + brownianVectorEval p.1.val
      p.2)) (ν.prod P) ∧
    HasFDerivAt (fun y => ∫ p : Iic T × (ι → C(ℝ≥0, ℝ)), F p.1 (y + brownianVectorEval p.1.val p.2)
      ∂ν.prod P)
      (∫ p : Iic T × (ι → C(ℝ≥0, ℝ)), fderiv ℝ (F p.1) (x +
          brownianVectorEval p.1.val p.2) ∂ν.prod P)
        x := by
  let := hB.probability
  have hv : Continuous (fun p : ℝ≥0 × (ι → C(ℝ≥0, ℝ)) => brownianVectorEval p.1 p.2) :=
    continuous_brownianVectorEval
  have hmap (y : EuclideanSpace ℝ ι) : Continuous (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) =>
      (p.1, y + brownianVectorEval p.1.val p.2)) :=
    continuous_fst.prodMk (continuous_const.add (hv.comp (continuous_fst.subtypeVal.prodMk
      continuous_snd)))
  -- Build a common integrable bound on a spatial unit ball.
  let R := fun w : ι → C(ℝ≥0, ℝ) => ‖vectorPathOn T w‖
  let g := fun p : Iic T × (ι → C(ℝ≥0, ℝ)) =>
    (C * Real.exp (a * (‖x‖ + 1))) * Real.exp (a * R p.2)
  have hg : Integrable g (ν.prod P) :=
    ((exp_prefix_norm_integrable hB a ha).const_mul (C * Real.exp (a * (‖x‖ + 1)))).comp_snd ν
  have hbound (y : EuclideanSpace ℝ ι) (hy : y ∈ Metric.ball x 1) (p : Iic T × (ι → C(ℝ≥0, ℝ))) :
      ‖F p.1 (y + brownianVectorEval p.1.val p.2)‖ +
        ‖fderiv ℝ (F p.1) (y + brownianVectorEval p.1.val p.2)‖ ≤ g p := by
    have hyx : ‖y‖ ≤ ‖x‖ + 1 := by
      have hn := norm_add_le x (y - x)
      rw [add_sub_cancel] at hn
      exact hn.trans (add_le_add_right (Metric.mem_ball.mp hy).le ‖x‖)
    have hn : ‖y + brownianVectorEval p.1.val p.2‖ ≤ ‖x‖ + 1 + R p.2 :=
      (norm_add_le _ _).trans (add_le_add hyx ((vectorPathOn T p.2).norm_coe_le_norm p.1))
    calc
      _ ≤ C * Real.exp (a * ‖y + brownianVectorEval p.1.val p.2‖) := hb _ _
      _ ≤ C * Real.exp (a * (‖x‖ + 1 + R p.2)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)) hC
      _ = g p := by dsimp only [g]; rw [mul_add, Real.exp_add, mul_assoc]
  -- Apply differentiation under the finite time-and-probability integral.
  have hval : Integrable (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) => F p.1 (x + brownianVectorEval p.1.val
    p.2)) (ν.prod P) :=
    hg.mono' (hcF.comp (hmap x)).aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound x (Metric.mem_ball_self zero_lt_one)
        p))
  have hder : Integrable (fun p : Iic T × (ι → C(ℝ≥0, ℝ)) => fderiv ℝ (F p.1) (x +
    brownianVectorEval p.1.val p.2)) (ν.prod P) :=
    hg.mono' (hcD.comp (hmap x)).aestronglyMeasurable (Filter.Eventually.of_forall fun p =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound x (Metric.mem_ball_self zero_lt_one) p))
  refine ⟨hval, hder, ?_⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun y => (hcF.comp (hmap y)).aestronglyMeasurable) hval
    (hcD.comp (hmap x)).aestronglyMeasurable _ hg
  · exact Filter.Eventually.of_forall fun p y _ => by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        ((hdF p.1).differentiable one_ne_zero (y + brownianVectorEval p.1.val p.2)).hasFDerivAt.comp
            y
          ((hasFDerivAt_id y).add_const (brownianVectorEval p.1.val p.2))
  · exact Filter.Eventually.of_forall fun p y hy =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound y hy p)

end PathLaws.FeynmanKacRegularityAux
