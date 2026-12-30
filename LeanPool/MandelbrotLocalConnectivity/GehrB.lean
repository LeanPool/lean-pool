/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import LeanPool.MandelbrotLocalConnectivity.GehrA
public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.Sobolev.Stepanov
public import TauCeti.Analysis.Complex.Wirtinger.Weyl
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Tactic.Linter.Style

/-! # The analytic definition of quasiconformality from the metric one (Gehring)

Let `ψ` satisfy the metric definition of quasiconformality with the constant `H` on the open set
`N ⊆ ℂ` (`MQc N ψ H`). Then

* `MQc.ae_differentiableAt`: `ψ` is real differentiable at almost every point of `N`;
* `MQc.sq_int`: `|Dψ|²` is locally integrable in `N`;
* `MQc.hasWeakFDerivOn`: the pointwise derivative is the distributional derivative of `ψ` on `N`;
  thus `ψ ∈ W^{1,2}_loc(N)`;
* `MQc.dilatation`: `|Dψ(z) v| ≤ H |Dψ(z) w|` for `|v| = |w|` wherever `ψ` is differentiable;
* `MQc.holomorphic`: if `∂Barψ = 0` almost everywhere on an open `V ⊆ N`, then `ψ` is holomorphic
  on `V` (with Weyl's lemma).
-/

@[expose] public section

open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped Real ENNReal Distributions ContDiff

namespace MLC.Gehr

variable {N : Set ℂ} {ψ : ℂ → ℂ} {H : ℝ}

/-! ## 1. Differentiability and square integrability -/

/-- the density of the image measure -/
noncomputable def dens (ψ : ℂ → ℂ) (B : Set ℂ) (z : ℂ) : ℝ := ((nu ψ B).rnDeriv volume z).toReal

lemma MQc.lip (h : MQc N ψ H) {z₀ : ℂ} {R : ℝ} (hB : closedBall z₀ R ⊆ N) :
    ∀ᵐ x : ℂ,
      x ∈ ball z₀ R →
        ∀ᶠ w in 𝓝 x, ‖ψ w - ψ x‖ ≤ √(H ^ 2 * (dens ψ (closedBall z₀ R) x + 1)) * ‖w - x‖ :=
  by
  have hBc := isCompact_closedBall z₀ R
  have := nu_finite hBc (h.cont.mono hB) (h.inj.mono hB)
  set ν := nu ψ (closedBall z₀ R)
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, ν.rnDeriv_lt_top volume] with x
    h1 h2 hx
  have h3 := (ENNReal.tendsto_toReal h2.ne).comp h1
  have h4 := h3.eventually_lt_const (lt_add_one (dens ψ (closedBall z₀ R) x))
  have h5 : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ closedBall z₀ R :=
    by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (mem_ball.1 hx))] with r hr
    exact closedBall_subset_closedBall' (by linarith [hr.2])
  have h6 :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ∀ w,
        dist w x = r → dist (ψ w) (ψ x) ≤ √(H ^ 2 * (dens ψ (closedBall z₀ R) x + 1)) * r :=
    by
    filter_upwards [h4, h5, h.met x (hB (ball_subset_closedBall hx)),
      self_mem_nhdsWithin] with r k1 k2 k3 hr w hw
    have hr0 : 0 < r := hr
    have k4 := inner h.cont h.inj hBc hB hr0 k2 k3 hw
    have k5 : ν.real (closedBall x r) ≤ (dens ψ (closedBall z₀ R) x + 1) * (r ^ 2 * π) :=
      by
      rw [Function.comp, ENNReal.toReal_div, Complex.volume_closedBall, ENNReal.toReal_mul,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hr0.le, ENNReal.coe_toReal,
        NNReal.coe_real_pi] at k1
      exact ((div_lt_iff₀ (by have := Real.pi_pos; positivity)).1 k1).le
    have hd : 0 ≤ dens ψ (closedBall z₀ R) x := ENNReal.toReal_nonneg
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have k6 := k4.trans (mul_le_mul_of_nonneg_left k5 (sq_nonneg H))
    refine le_of_mul_le_mul_left ?_ Real.pi_pos
    calc
      _ ≤ _ := k6
      _ = _ := by ring
  have h7 : Tendsto (fun w => dist w x) (𝓝[≠] x) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, by filter_upwards [self_mem_nhdsWithin] with w hw using dist_pos.2 hw⟩
    have :=
      ((continuous_id.dist (continuous_const (y := x))).tendsto x).mono_left
        (nhdsWithin_le_nhds (s := { x }ᶜ))
    simpa using this
  have h8 := eventually_nhdsWithin_iff.1 (h7.eventually h6)
  filter_upwards [h8] with w hw
  rcases eq_or_ne w x with rfl | hne
  · simp
  · rw [← dist_eq_norm, ← dist_eq_norm]; exact hw hne w rfl

/-- **a metrically quasiconformal map is differentiable almost everywhere** -/
theorem MQc.ae_differentiableAt (h : MQc N ψ H) :
    ∀ᵐ z ∂volume.restrict N, DifferentiableAt ℝ ψ z :=
  by
  rw [ae_restrict_iff' h.isOpen.measurableSet, ae_iff]
  refine measure_null_of_locally_null _ fun z hz => ?_
  rw [mem_ofPred_eq, Classical.not_imp] at hz
  obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hz.1)
  refine ⟨_, inter_mem_nhdsWithin _ (ball_mem_nhds z hR), ?_⟩
  classical
  have h1 :
    ∀ᵐ x : ℂ,
      ∃ C : ℝ,
        ∀ᶠ y in 𝓝 x, ‖(ball z R).indicator ψ y - (ball z R).indicator ψ x‖ ≤ C * ‖y - x‖ :=
    by
    filter_upwards [h.lip hB,
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume z R)] with x k1 k2
    by_cases hx : x ∈ ball z R
    · refine ⟨√(H ^ 2 * (dens ψ (closedBall z R) x + 1)), ?_⟩
      filter_upwards [k1 hx, isOpen_ball.mem_nhds hx] with w hw hwb
      rw [indicator_of_mem hx, indicator_of_mem hwb]; exact hw
    · have k3 : x ∈ (closedBall z R)ᶜ := fun k =>
        by
        rcases (mem_closedBall.1 k).lt_or_eq with k4 | k4
        · exact hx k4
        · exact k2 k4
      refine ⟨0, ?_⟩
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds k3] with w hw
      rw [indicator_of_notMem hx,
        indicator_of_notMem fun k => hw (ball_subset_closedBall k)];
      simp
  have h2 := NoWanderingDomains.Stepanov.ae_differentiableAt_of_ae_limsup_slope_lt_top h1
  refine measure_mono_null ?_ (ae_iff.1 h2)
  rintro x ⟨hx, hxb⟩ hd
  refine hx fun _ => hd.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hxb] with w hw
  rw [indicator_of_mem hw]

/-- a.e. statements on `N` in the unrestricted form -/
lemma MQc.ae_diff (h : MQc N ψ H) : ∀ᵐ z : ℂ, z ∈ N → DifferentiableAt ℝ ψ z :=
  (ae_restrict_iff' h.isOpen.measurableSet).1 h.ae_differentiableAt

/-- **`|Dψ|²` is locally integrable** -/
theorem MQc.sq_int (h : MQc N ψ H) {z₀ : ℂ} {R : ℝ} (hB : closedBall z₀ R ⊆ N) :
    IntegrableOn (fun z => ‖fderiv ℝ ψ z‖ ^ 2) (ball z₀ R) :=
  by
  have := nu_finite (isCompact_closedBall z₀ R) (h.cont.mono hB) (h.inj.mono hB)
  have h1 : IntegrableOn (fun z => H ^ 2 * (dens ψ (closedBall z₀ R) z + 1)) (ball z₀ R) :=
    ((Integrable.integrableOn
              (Measure.integrable_toReal_rnDeriv (μ := nu ψ (closedBall z₀ R)) (ν :=
                volume))).add
          (integrableOn_const measure_ball_lt_top.ne)).const_mul
      _
  refine
    h1.mono' ((measurable_fderiv ℝ ψ).norm.pow_const 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_ball).2 ?_)
  filter_upwards [h.lip hB, h.ae_diff] with z k1 k2 hz
  have hd : 0 ≤ dens ψ (closedBall z₀ R) z := ENNReal.toReal_nonneg
  have k3 :=
    (k2 (hB (ball_subset_closedBall hz))).hasFDerivAt.le_of_lip' (Real.sqrt_nonneg _)
      (k1 hz)
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ √(H ^ 2 * (dens ψ (closedBall z₀ R) z + 1)) ^ 2 := by gcongr
    _ = _ := Real.sq_sqrt (by positivity)

lemma MQc.int_ball (h : MQc N ψ H) {z₀ : ℂ} {R : ℝ} (hB : closedBall z₀ R ⊆ N) :
    IntegrableOn (fun z => ‖fderiv ℝ ψ z‖) (ball z₀ R) :=
  by
  refine
    (((integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)).add (h.sq_int hB)).mono'
      (measurable_fderiv ℝ ψ).norm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_norm]; simp only [Pi.add_apply];
  nlinarith [sq_nonneg (‖fderiv ℝ ψ z‖ - 1), norm_nonneg (fderiv ℝ ψ z)]

/-! ## 2. Integration by parts -/

/-- the coordinates `(y, x) ↦ x + i y` preserve the measure -/
lemma ln_mp : MeasurePreserving (fun p : ℝ × ℝ => ln p.1 p.2) volume volume :=
  by
  have h1 :=
    (Complex.volume_preserving_equiv_real_prod.symm).comp
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν :=
        (volume : Measure ℝ)))
  have e : (fun p : ℝ × ℝ => ln p.1 p.2) = measurableEquivRealProd.symm ∘ Prod.swap := by
    funext p; apply Complex.ext <;> simp [measurableEquivRealProd_symm_apply]
  rw [e]; exact h1

/-- the fundamental theorem of calculus for complex-valued absolutely continuous functions
-/
lemma ftc {u : ℝ → ℂ} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    (hd : ∀ᵐ x : ℝ, DifferentiableAt ℝ u x) (hi : IntervalIntegrable (deriv u) volume a b) :
    ∫ x in a..b, deriv u x = u b - u a :=
  by
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ x in a..b, deriv u x) = L (u b - u a) := fun L =>
    by
    have h1 : AbsolutelyContinuousOnInterval (fun x => L (u x)) a b :=
      by
      refine
        squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (fun E => ?_)
          (by simpa using Tendsto.const_mul ‖L‖ hu)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => L.lipschitzWith.dist_le_mul _ _
    rw [← L.intervalIntegral_comp_comm hi, map_sub, ← h1.integral_deriv_eq_sub]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hd] with x hx _
    exact ((L.hasFDerivAt.comp_hasDerivAt x hx.hasDerivAt).deriv).symm
  exact Complex.ext (key reCLM) (key imCLM)

/-- the product of a test function and `ψ` -/
noncomputable def pr (φ : ℂ → ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := φ z • ψ z

variable {φ : ℂ → ℝ}

lemma pr_fderiv_off {z : ℂ} (hz : z ∉ tsupport φ) : pr φ ψ =ᶠ[𝓝 z] fun _ => 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
  simp [pr, hw]

lemma pr_ae (h : MQc N ψ H) (hφ : ContDiff ℝ 1 φ) (hs : tsupport φ ⊆ N) :
    ∀ᵐ z : ℂ,
      DifferentiableAt ℝ (pr φ ψ) z ∧
        ∀ v, fderiv ℝ (pr φ ψ) z v = fderiv ℝ φ z v • ψ z + φ z • fderiv ℝ ψ z v :=
  by
  filter_upwards [h.ae_diff] with z hz
  by_cases hzs : z ∈ tsupport φ
  · have h1 :=
      ((hφ.differentiable one_ne_zero) z).hasFDerivAt.smul (hz (hs hzs)).hasFDerivAt
    have h2 : HasFDerivAt (pr φ ψ) _ z := h1
    refine ⟨h2.differentiableAt, fun v => ?_⟩
    rw [h2.fderiv]; simp [add_comm]
  · have h1 := pr_fderiv_off (ψ := ψ) hzs
    refine ⟨(differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq h1, fun v => ?_⟩
    have h2 : φ =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hzs
    rw [h1.fderiv_eq, h2.fderiv_eq, h2.self_of_nhds]; simp

lemma pr_int (h : MQc N ψ H) (hφ : ContDiff ℝ 1 φ) {z₀ : ℂ} {s : ℝ}
    (hB : closedBall z₀ s ⊆ N) (hs : tsupport φ ⊆ ball z₀ s) (v : ℂ) :
    Integrable fun z => fderiv ℝ (pr φ ψ) z v :=
  by
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall z₀ s).of_isClosed_subset (isClosed_tsupport φ)
      (hs.trans ball_subset_closedBall)
  obtain ⟨C₁, h1⟩ :=
    (isCompact_closedBall z₀ s).exists_bound_of_continuousOn hφ.continuous.continuousOn
  obtain ⟨C₂, h2⟩ :=
    (isCompact_closedBall z₀ s).exists_bound_of_continuousOn
      (hφ.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨C₃, h3⟩ :=
    (isCompact_closedBall z₀ s).exists_bound_of_continuousOn (h.cont.mono hB)
  rw [← integrableOn_iff_integrable_of_support_subset (s := ball z₀ s)]
  · refine
      (((integrableOn_const (C := C₂ * ‖v‖ * C₃) measure_ball_lt_top.ne)).add
            ((h.int_ball hB).const_mul (C₁ * ‖v‖))).mono'
        (measurable_fderiv_apply_const ℝ _ v).aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_ball).2 ?_)
    filter_upwards [pr_ae h hφ ((hs.trans ball_subset_closedBall).trans hB)] with z hz hzb
    have hz' := ball_subset_closedBall hzb
    have k1 := h1 z hz'; have k2 := h2 z hz'; have k3 := h3 z hz'
    rw [hz.2 v]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul];
      exact
        mul_le_mul (((fderiv ℝ φ z).le_opNorm v).trans (by gcongr)) k3 (norm_nonneg _)
          (mul_nonneg ((norm_nonneg _).trans k2) (norm_nonneg _))
    · rw [norm_smul]
      calc
        _ ≤ C₁ * (‖fderiv ℝ ψ z‖ * ‖v‖) :=
          mul_le_mul k1 ((fderiv ℝ ψ z).le_opNorm v) (norm_nonneg _)
            ((norm_nonneg _).trans k1)
        _ = _ := by ring
  · intro z hz
    by_contra hzb
    exact hz (by simp [(pr_fderiv_off (ψ := ψ) fun k => hzb (hs k)).fderiv_eq])

/-- the horizontal derivative of `φ ψ` has integral `0` -/
lemma horiz (h : MQc N ψ H) (hφ : ContDiff ℝ 1 φ) {z₀ : ℂ} {s : ℝ} (hs0 : 0 < s)
    (hB : closedBall z₀ (3 * s) ⊆ N) (hs : tsupport φ ⊆ ball z₀ s) :
    ∫ z, fderiv ℝ (pr φ ψ) z 1 = 0 :=
  by
  have hB1 : closedBall z₀ s ⊆ N := (closedBall_subset_closedBall (by linarith)).trans hB
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall z₀ s).of_isClosed_subset (isClosed_tsupport φ)
      (hs.trans ball_subset_closedBall)
  have hint := pr_int h hφ hB1 hs 1
  have hdiff := pr_ae h hφ ((hs.trans ball_subset_closedBall).trans hB1)
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc one_ne_zero
  have hmeas :
    AEStronglyMeasurable (fun z => fderiv ℝ (pr φ ψ) z 1)
      (Measure.map (fun p : ℝ × ℝ => ln p.1 p.2) volume) :=
    by rw [ln_mp.map_eq]; exact hint.1
  have h1 : ∫ z, fderiv ℝ (pr φ ψ) z 1 = ∫ p : ℝ × ℝ, fderiv ℝ (pr φ ψ) (ln p.1 p.2) 1 := by
    rw [← integral_map ln_mp.measurable.aemeasurable hmeas, ln_mp.map_eq]
  have hint' :
    Integrable (fun p : ℝ × ℝ => fderiv ℝ (pr φ ψ) (ln p.1 p.2) 1) (volume.prod volume) :=
    (ln_mp.integrable_comp hint.1).2 hint
  rw [h1]
  refine (integral_prod _ hint').trans ?_
  refine integral_eq_zero_of_ae ?_
  have hd2 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), DifferentiableAt ℝ (pr φ ψ) (ln p.1 p.2) :=
    ln_mp.quasiMeasurePreserving.ae (hdiff.mono fun z hz => hz.1)
  filter_upwards [h.ac_line hs0 hB, hint'.prod_right_ae, Measure.ae_ae_of_ae_prod hd2] with
    y k1 k2 k3
  have off : ∀ x, ln y x ∉ ball z₀ s → pr φ ψ =ᶠ[𝓝 (ln y x)] fun _ => 0 := fun x hx =>
    pr_fderiv_off fun k => hx (hs k)
  have offD : ∀ x, ln y x ∉ ball z₀ s → fderiv ℝ (pr φ ψ) (ln y x) 1 = 0 := fun x hx => by
    simp [(off x hx).fderiv_eq]
  by_cases hy : |y - z₀.im| ≤ s
  swap
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun x => offD x fun k => hy ?_)
    rw [mem_ball, dist_eq_norm] at k
    have := (abs_im_le_norm _).trans_lt k
    rw [sub_im, ln_im] at this; exact this.le
  have offx : ∀ x, s ≤ |x - z₀.re| → ln y x ∉ ball z₀ s := fun x hx k =>
    by
    rw [mem_ball, dist_eq_norm] at k
    have := (abs_re_le_norm _).trans_lt k
    rw [sub_re, ln_re] at this; linarith
  have hln : ∀ x, HasDerivAt (ln y) 1 x := fun x =>
    by
    have := (ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * I)
    have e : ln y = fun x => ofRealCLM x + (y : ℂ) * I := rfl
    rw [e]; simpa using this
  have hder :
    ∀ x,
      DifferentiableAt ℝ (pr φ ψ) (ln y x) →
        HasDerivAt (fun x => pr φ ψ (ln y x)) (fderiv ℝ (pr φ ψ) (ln y x) 1) x :=
    fun x hx => hx.hasFDerivAt.comp_hasDerivAt x (hln x)
  have hab : z₀.re - s ≤ z₀.re + s := by linarith
  have h2 :
    ∫ x, fderiv ℝ (pr φ ψ) (ln y x) 1 =
      ∫ x in (z₀.re - s)..(z₀.re + s), fderiv ℝ (pr φ ψ) (ln y x) 1 :=
    by
    rw [intervalIntegral.integral_of_le hab]
    refine
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => offD x (offx x ?_)).symm
    by_contra k
    rw [not_le, abs_lt] at k
    exact hx ⟨by linarith, by linarith⟩
  have hae : ∀ᵐ x : ℝ, fderiv ℝ (pr φ ψ) (ln y x) 1 = deriv (fun x => pr φ ψ (ln y x)) x :=
    by filter_upwards [k3] with x hx using (hder x hx).deriv.symm
  have hAC :
    AbsolutelyContinuousOnInterval (fun x => pr φ ψ (ln y x)) (z₀.re - s) (z₀.re + s) :=
    by
    have k4 : LipschitzWith K fun x => φ (ln y x) := fun x x' =>
      by
      have := hK (ln y x) (ln y x')
      rwa [edist_dist (ln y x), dist_ln, ← Real.dist_eq, ← edist_dist] at this
    exact (k4.lipschitzOnWith.absolutelyContinuousOnInterval).smul (k1 hy)
  rw [Pi.zero_apply]
  refine h2.trans ?_
  rw [intervalIntegral.integral_congr_ae (hae.mono fun x hx _ => hx),
    ftc hAC (k3.mono fun x hx => (hder x hx).differentiableAt)
      ((k2.congr hae).intervalIntegrable),
    (off _ (offx _ (by simp [abs_of_pos hs0]))).self_of_nhds,
    (off _ (offx _ (by simp [abs_of_pos hs0]))).self_of_nhds, sub_zero]

/-! ## 3. All directions -/

/-- multiplication by `i` -/
noncomputable def rotI : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨I, by simp [Submonoid.unitSphere]⟩

@[simp] lemma rotI_apply (z : ℂ) : rotI z = I * z := rfl

lemma MQc.rot (h : MQc N ψ H) : MQc (rotI ⁻¹' N) (ψ ∘ rotI) H
    where
  isOpen := h.isOpen.preimage rotI.continuous
  cont := h.cont.comp rotI.continuous.continuousOn fun _ hz => hz
  inj := fun z hz w hw e => rotI.injective (h.inj hz hw e)
  met := fun z hz =>
    (h.met _ hz).mono fun r hr a b ha hb =>
      hr _ _ (by rw [rotI.dist_map]; exact ha) (by rw [rotI.dist_map]; exact hb)

lemma vert (h : MQc N ψ H) (hφ : ContDiff ℝ 1 φ) {z₀ : ℂ} {s : ℝ} (hs0 : 0 < s)
    (hB : closedBall z₀ (3 * s) ⊆ N) (hs : tsupport φ ⊆ ball z₀ s) :
    ∫ z, fderiv ℝ (pr φ ψ) z I = 0 :=
  by
  have h1 :=
    horiz (φ := φ ∘ rotI) (z₀ := rotI.symm z₀) h.rot (hφ.comp rotI.contDiff) hs0
      (by intro z hz; exact hB (by rwa [mem_closedBall, ← rotI.dist_map, rotI.apply_symm_apply]
          at hz))
      (by
        intro z hz
        have h2 : rotI z ∈ tsupport φ :=
          by
          have h3 : tsupport (φ ∘ rotI) ⊆ rotI ⁻¹' tsupport φ :=
            closure_minimal (fun w hw => subset_tsupport φ hw)
              ((isClosed_tsupport φ).preimage rotI.continuous)
          exact h3 hz
        have h3 := hs h2
        rwa [mem_ball, ← rotI.dist_map, rotI.apply_symm_apply])
  have e : pr (φ ∘ rotI) (ψ ∘ rotI) = pr φ ψ ∘ rotI.toContinuousLinearEquiv := rfl
  have h2 : ∀ z, fderiv ℝ (pr (φ ∘ rotI) (ψ ∘ rotI)) z 1 = fderiv ℝ (pr φ ψ) (rotI z) I :=
    fun z => by
    rw [e, ContinuousLinearEquiv.comp_right_fderiv]
    change fderiv ℝ (pr φ ψ) (rotI z) (rotI 1) = _
    rw [rotI_apply 1, mul_one]
  simp only [h2] at h1
  rwa [rotI.measurePreserving.integral_comp rotI.toHomeomorph.measurableEmbedding fun z =>
      fderiv ℝ (pr φ ψ) z I] at
    h1

lemma int_dir {L : ℂ → ℂ →L[ℝ] ℂ} (h1 : Integrable fun z => L z 1) (h2 : Integrable fun z => L z
    I) (k1 : ∫ z, L z 1 = 0) (k2 : ∫ z, L z I = 0) (v : ℂ) : ∫ z, L z v = 0 := by
  have e0 : v = v.re • (1 : ℂ) + v.im • I := by apply Complex.ext <;> simp
  have e : ∀ z, L z v = v.re • L z 1 + v.im • L z I := fun z => by
    conv_lhs => rw [e0, map_add, map_smul, map_smul]
  have h3 : Integrable (fun z => v.re • L z 1) := Integrable.fun_smul v.re h1
  have h4 : Integrable (fun z => v.im • L z I) := Integrable.fun_smul v.im h2
  have e3 : ∫ z, v.re • L z 1 = 0 := by rw [integral_smul, k1, smul_zero]
  have e4 : ∫ z, v.im • L z I = 0 := by rw [integral_smul, k2, smul_zero]
  calc ∫ z, L z v = ∫ z, (v.re • L z 1 + v.im • L z I) := integral_congr_ae (Eventually.of_forall e)
    _ = (∫ z, v.re • L z 1) + ∫ z, v.im • L z I := integral_add h3 h4
    _ = 0 := by rw [e3, e4, add_zero]

lemma all_dir (h : MQc N ψ H) (hφ : ContDiff ℝ 1 φ) {z₀ : ℂ} {s : ℝ} (hs0 : 0 < s)
    (hB : closedBall z₀ (3 * s) ⊆ N) (hs : tsupport φ ⊆ ball z₀ s) (v : ℂ) :
    Integrable (fun z => fderiv ℝ (pr φ ψ) z v) ∧ ∫ z, fderiv ℝ (pr φ ψ) z v = 0 :=
  by
  have hB1 : closedBall z₀ s ⊆ N := (closedBall_subset_closedBall (by linarith)).trans hB
  exact
    ⟨pr_int h hφ hB1 hs v,
      int_dir (pr_int h hφ hB1 hs 1) (pr_int h hφ hB1 hs I) (horiz h hφ hs0 hB hs)
        (vert h hφ hs0 hB hs) v⟩

/-- **`∫ D(φ ψ) v = 0`** for every test function `φ` with compact support in `N` -/
theorem MQc.integral_fderiv (h : MQc N ψ H) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hs : tsupport φ ⊆ N) (v : ℂ) :
    Integrable (fun z => fderiv ℝ (pr φ ψ) z v) ∧ ∫ z, fderiv ℝ (pr φ ψ) z v = 0 :=
  by
  have h1 : ∀ z : N, ∃ s > 0, closedBall (z : ℂ) (3 * s) ⊆ N := fun z =>
    by
    obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds z.property)
    exact ⟨R / 3, by positivity, by rwa [mul_div_cancel₀ _ three_ne_zero]⟩
  choose s hs0 hsB using h1
  obtain ⟨t, ht⟩ :=
    hφc.elim_finite_subcover (fun z : N => ball (z : ℂ) (s z)) (fun _ => isOpen_ball)
      fun z hz => mem_iUnion.2 ⟨⟨z, hs hz⟩, mem_ball_self (hs0 _)⟩
  obtain ⟨χ, hχ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ ℂ)
      (isClosed_tsupport φ) (fun z : t => ball ((z : N) : ℂ) (s z)) (fun _ => isOpen_ball)
      (ht.trans fun z hz => by
        obtain ⟨w, hw, hz⟩ := mem_iUnion₂.1 hz
        exact mem_iUnion.2 ⟨⟨w, hw⟩, hz⟩)
  have hsum : pr φ ψ = fun z => ∑ i : t, pr (fun z => χ i z * φ z) ψ z :=
    by
    funext z
    simp only [pr, ← Finset.sum_smul, ← Finset.sum_mul]
    by_cases hz : z ∈ tsupport φ
    · rw [← finsum_eq_sum_of_fintype, χ.sum_eq_one hz, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hC : ∀ i : t, ContDiff ℝ 1 fun z => χ i z * φ z := fun i =>
    ((contMDiff_iff_contDiff.1 (χ i).contMDiff).of_le (by simp)).mul (hφ.of_le (by simp))
  have hS : ∀ i : t, tsupport (fun z => χ i z * φ z) ⊆ ball ((i : N) : ℂ) (s i) := fun i =>
    (tsupport_mul_subset_left (f := fun z => χ i z) (g := φ)).trans (hχ i)
  have hi := fun i : t => all_dir h (hC i) (hs0 i) (hsB i) (hS i) v
  have hae :
    ∀ᵐ z : ℂ, ∑ i : t, fderiv ℝ (pr (fun z => χ i z * φ z) ψ) z v = fderiv ℝ (pr φ ψ) z v :=
    by
    have :=
      ae_all_iff.2 fun i : t =>
        pr_ae h (hC i)
          (((hS i).trans ball_subset_closedBall).trans
            ((closedBall_subset_closedBall (by linarith [hs0 i])).trans (hsB i)))
    filter_upwards [this] with z hz
    rw [hsum, fderiv_fun_sum fun i _ => (hz i).1]; simp
  refine ⟨(integrable_finsetSum _ fun i _ => (hi i).1).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_finsetSum _ fun i _ => (hi i).1]
  exact Finset.sum_eq_zero fun i _ => (hi i).2

/-! ## 4. The theorems -/

lemma MQc.locInt (h : MQc N ψ H) (v : ℂ) :
    LocallyIntegrableOn (fun z => fderiv ℝ ψ z v) N := fun z hz =>
  by
  obtain ⟨R, hR, hB⟩ := nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds hz)
  refine
    ⟨ball z R, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hR),
      ((h.int_ball hB).mul_const ‖v‖).mono'
        (measurable_fderiv_apply_const ℝ ψ v).aestronglyMeasurable
        (Eventually.of_forall fun w => (fderiv ℝ ψ w).le_opNorm v)⟩

/--
**Gehring: the metric definition of quasiconformality implies the analytic one.** The pointwise
derivative of `ψ`, which exists almost everywhere, is the distributional derivative
on `N`. With `MQc.sq_int`: `ψ ∈ W^{1,2}_loc(N)`. -/
theorem MQc.hasWeakFDerivOn (h : MQc N ψ H) :
    TauCeti.HasWeakFDerivOn volume ⟨N, h.isOpen⟩ ψ (fderiv ℝ ψ) :=
  by
  refine
    TauCeti.hasWeakFDerivOn_iff.2 fun v =>
      TauCeti.hasWeakLineDerivOn_iff_testFunction.2
        ⟨inferInstance, h.cont.locallyIntegrableOn h.isOpen.measurableSet, h.locInt v,
          fun φ => ?_⟩
  have h1 := h.integral_fderiv φ.contDiff φ.hasCompactSupport φ.tsupport_subset v
  have hd : Differentiable ℝ (φ : ℂ → ℝ) := φ.contDiff.differentiable (by simp)
  have h2 :
    ∀ᵐ z : ℂ,
      fderiv ℝ (pr φ ψ) z v =
        lineDeriv ℝ (φ : ℂ → ℝ) z v • ψ z + (φ : ℂ → ℝ) z • fderiv ℝ ψ z v :=
    by
    filter_upwards [pr_ae h (φ.contDiff.of_le (by simp)) φ.tsupport_subset] with z hz
    rw [hz.2 v, (hd z).lineDeriv_eq_fderiv]
  have h3 : Integrable fun z => (φ : ℂ → ℝ) z • fderiv ℝ ψ z v :=
    φ.integrable_smul (Ω := ⟨N, h.isOpen⟩) (h.locInt v)
  have h4 : Integrable fun z => lineDeriv ℝ (φ : ℂ → ℝ) z v • ψ z :=
    by
    refine ((h1.1.congr h2).sub h3).congr (Eventually.of_forall fun z => ?_)
    simp
  rw [eq_neg_iff_add_eq_zero, ← integral_add h4 h3, ← integral_congr_ae h2, h1.2]

/-- **the dilatation**: at a point of differentiability, `|Dψ v| ≤ H |Dψ w|` for `|v| = |w|`
-/
theorem MQc.dilatation (h : MQc N ψ H) {z : ℂ} (hz : z ∈ N) (hd : DifferentiableAt ℝ ψ z)
    {v w : ℂ} (hvw : ‖v‖ = ‖w‖) : ‖fderiv ℝ ψ z v‖ ≤ H * ‖fderiv ℝ ψ z w‖ :=
  by
  rcases eq_or_ne v 0 with rfl | hv
  · have : w = 0 := by simpa using hvw.symm
    simp [this]
  have lim :
    ∀ u : ℂ,
      Tendsto (fun t : ℝ => t⁻¹ * dist (ψ (z + t • u)) (ψ z)) (𝓝[>] 0)
        (𝓝 ‖fderiv ℝ ψ z u‖) :=
    fun u =>
    by
    have h1 := (hd.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right.norm
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_of_lt ht), dist_eq_norm]
  have h2 : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝[>] 0) (𝓝[>] 0) :=
    by
    refine
      tendsto_nhdsWithin_iff.2
        ⟨?_, by
          filter_upwards [self_mem_nhdsWithin] with t ht using
            mul_pos ht (norm_pos_iff.2 hv)⟩
    have :=
      (continuous_mul_const ‖v‖).tendsto (0 : ℝ) |>.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine le_of_tendsto_of_tendsto (lim v) ((lim w).const_mul H) ?_
  filter_upwards [h2.eventually (h.met z hz), self_mem_nhdsWithin] with t k1 ht
  have ht0 : 0 < t := ht
  have k2 : ∀ u : ℂ, dist (z + t • u) z = t * ‖u‖ := fun u => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
  have k3 := k1 (z + t • v) (z + t • w) (k2 v) (by rw [k2, hvw])
  calc
    _ ≤ t⁻¹ * (H * dist (ψ (z + t • w)) (ψ z)) := by gcongr
    _ = _ := by ring

/--
**A metrically quasiconformal map with `∂Barψ = 0` almost everywhere on an open set is holomorphic
there.**
-/
theorem MQc.holomorphic (h : MQc N ψ H) {V : Set ℂ} (hV : IsOpen V) (hVN : V ⊆ N)
    (hd : ∀ᵐ z ∂volume.restrict V, fderiv ℝ ψ z I = I * fderiv ℝ ψ z 1) :
    DifferentiableOn ℂ ψ V :=
  by
  have h1 : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ ψ (fderiv ℝ ψ) :=
    h.hasWeakFDerivOn.mono hVN
  have h2 :=
    TauCeti.hasWeakConjWirtingerDerivOn_of_hasWeakLineDerivOn (h1.hasWeakLineDerivOn 1)
      (h1.hasWeakLineDerivOn I)
  have h3 : TauCeti.HasWeakConjWirtingerDerivOn volume ⟨V, hV⟩ ψ 0 :=
    by
    refine h2.congr_ae_deriv ?_
    filter_upwards [hd] with z hz
    simp only [smul_eq_mul, Pi.zero_apply, hz]
    linear_combination (2 : ℂ)⁻¹ * fderiv ℝ ψ z 1 * I_mul_I
  exact h3.differentiableOn (h.cont.mono hVN)

/-- the same with complex differentiability almost everywhere -/
theorem MQc.holomorphic' (h : MQc N ψ H) {V : Set ℂ} (hV : IsOpen V) (hVN : V ⊆ N)
    (hd : ∀ᵐ z ∂volume.restrict V, DifferentiableAt ℂ ψ z) : DifferentiableOn ℂ ψ V :=
  h.holomorphic hV hVN
    (hd.mono fun z hz => by
      rw [hz.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', ←
        smul_eq_mul, ← map_smul, smul_eq_mul, mul_one])

end MLC.Gehr
