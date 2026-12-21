/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.OrientedIntervalTest

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.OrientedInterval
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Analysis.L2Differentiation

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Compactly supported translations in spatial L² -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Convolution Topology ENNReal ContDiff
namespace GaussianAnalysis

/-- The reflected translate of a continuous compactly supported function in L²;
used for the spatial tests in [BI-3.1]. -/
def reflectedTranslateL2 (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (y : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  ((hf.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
    (hc.comp_homeomorph (Homeomorph.subLeft y))).toLp (fun x => f (y - x))

private theorem reflectedTranslateL2_coe (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (y : ℝ) :
    (reflectedTranslateL2 f hf hc y : ℝ → ℝ) =ᵐ[volume] fun x => f (y - x) :=
  MemLp.coeFn_toLp _

private theorem compact_taylor_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {C : ℝ} (hC : ∀ x, ‖deriv (deriv f) x‖ ≤ C) (a b : ℝ) :
    ‖f b - f a - (b - a) * deriv f a‖ ≤ C * ‖b - a‖ ^ 2 := by
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  -- A bounded second derivative makes the first derivative Lipschitz.
  have hlip (u v : ℝ) : ‖deriv f v - deriv f u‖ ≤ C * ‖v - u‖ :=
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hdf.differentiable (by simp) x) (fun x _ => hC x)
      (mem_univ u) (mem_univ v)
  -- Apply the mean value estimate once more to the first-order remainder.
  have hrem := (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - f a - (t - a) * deriv f a)
    (f' := fun t => deriv f t - deriv f a)
    (fun t _ => by
      simpa only [Pi.sub_def, id_eq, one_mul] using
        (((hf.differentiable (by simp) t).hasDerivAt.sub_const (f a)).sub
          (((hasDerivAt_id t).sub_const a).mul_const (deriv f a))).hasDerivWithinAt
          (s := segment ℝ a b))
    (fun t ht => (hlip a t).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment ht) (le_trans (norm_nonneg _) (hC 0))))
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  simpa only [sub_self, zero_mul, sub_zero, mul_assoc, pow_two] using hrem

/-- Reflected translations of a smooth compactly supported scalar function
are differentiable in L², with the reflected translate of its derivative;
[BI-3.1]. -/
theorem hasDerivAt_reflectedTranslateL2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (y : ℝ) :
    HasDerivAt (reflectedTranslateL2 f hf.continuous hc)
      (reflectedTranslateL2 (deriv f) (hf.continuous_deriv (by simp)) hc.deriv y) y := by
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨C, hC⟩ := hc.deriv.deriv.exists_bound_of_continuous
    (hdf.continuous_deriv (by simp))
  -- All nearby translates and their derivatives have one compact support bound.
  let K : Set ℝ := (fun p : ℝ × ℝ => p.1 - p.2) '' (Icc (y - 1) (y + 1) ×ˢ tsupport f)
  have hK : IsCompact K := (isCompact_Icc.prod hc).image (continuous_fst.sub continuous_snd)
  let F := reflectedTranslateL2 f hf.continuous hc
  let D := reflectedTranslateL2 (deriv f) (hf.continuous_deriv (by simp)) hc.deriv y
  have hz (t x : ℝ) (ht : t ∈ Icc (y - 1) (y + 1)) (hx : x ∉ K) : f (t - x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    apply hx
    exact ⟨(t, t - x), ⟨ht, hm⟩, by dsimp; ring⟩
  have hdz (x : ℝ) (hx : x ∉ K) : deriv f (y - x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    apply hx
    exact ⟨(y, y - x), ⟨⟨by linarith, by linarith⟩, tsupport_deriv_subset hm⟩,
      by dsimp; ring⟩
  -- Compare the pointwise Taylor remainder with the common finite support.
  apply hasDerivAt_L2_of_finite_indicator volume F D y C K hK.measurableSet hK.measure_lt_top
  filter_upwards [Metric.ball_mem_nhds y zero_lt_one] with t ht
  have ht' : t ∈ Icc (y - 1) (y + 1) := by
    change dist t y < 1 at ht
    rw [Real.dist_eq, abs_lt] at ht
    constructor <;> linarith
  filter_upwards [Lp.coeFn_sub (F t - F y) ((t - y) • D),
    Lp.coeFn_sub (F t) (F y), Lp.coeFn_smul (t - y) D,
    reflectedTranslateL2_coe f hf.continuous hc t,
    reflectedTranslateL2_coe f hf.continuous hc y,
    reflectedTranslateL2_coe (deriv f) (hf.continuous_deriv (by simp)) hc.deriv y]
    with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply,
    h4, h5, h6, smul_eq_mul]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, mul_one]
    simpa only [sub_sub_sub_cancel_right] using compact_taylor_bound hf hC (y - x) (t - x)
  · rw [indicator_of_notMem hx, mul_zero, hz t x ht' hx,
      hz y x ⟨by linarith, by linarith⟩ hx, hdz x hx]
    simp only [sub_self, mul_zero, norm_zero, le_refl]

/-- Reflected translations of a smooth compactly supported function are smooth
as L²-valued maps, by iterating the translation derivative; [BI-3.1]. -/
theorem contDiff_reflectedTranslateL2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ContDiff ℝ ∞ (reflectedTranslateL2 f hf.continuous hc) := by
  have hall (n : ℕ) : ∀ (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g)
      (hk : HasCompactSupport g), ContDiff ℝ n (reflectedTranslateL2 g hg.continuous hk) := by
    intro g hg hk
    induction n generalizing g with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun y =>
        (hasDerivAt_reflectedTranslateL2 hg hk y).continuousAt))
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hasDerivAt_reflectedTranslateL2 hg hk y).differentiableAt,
        (by simp), ?_⟩
      have hd : deriv (reflectedTranslateL2 g hg.continuous hk) =
          reflectedTranslateL2 (deriv g) (hg.continuous_deriv (by simp)) hk.deriv :=
        funext (fun y => (hasDerivAt_reflectedTranslateL2 hg hk y).deriv)
      rw [hd]
      exact ih (deriv g) (contDiff_infty_iff_deriv.mp hg).2 hk.deriv
  exact contDiff_infty.mpr (fun n => hall n f hf hc)

/-- Differentiating a smooth even function gives an odd function; [BI-3.1]. -/
theorem odd_deriv_of_even {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) : Function.Odd (deriv f) := by
  intro x
  have hd := ((hf.differentiable (by simp) (-x)).hasDerivAt).comp x
    (hasDerivAt_neg x)
  have heq : f ∘ Neg.neg = f := funext he
  rw [heq] at hd
  have hu := hd.unique ((hf.differentiable (by simp) x).hasDerivAt)
  linarith only [hu]

/-- The primitive of an even smooth probability density is smooth, odd and
bounded by one half; [BI-3.1], [BI-3.3]. -/
theorem even_probability_primitive {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hm : (∫ x, f x) = 1) :
    (∀ d, IntervalIntegrable f volume 0 d) ∧
    ContDiff ℝ ∞ (fun d => ∫ z in 0..d, f z) ∧
    Function.Odd (fun d => ∫ z in 0..d, f z) ∧
    (∀ d, HasDerivAt (fun d => ∫ z in 0..d, f z) (f d) d) ∧
    (∀ d, |∫ z in 0..d, f z| ≤ 1 / 2) ∧
    Function.Odd (deriv f) ∧ deriv f 0 = 0 := by
  -- The fundamental theorem identifies the derivative, hence all higher regularity.
  have hd (d : ℝ) : HasDerivAt (fun d => ∫ z in 0..d, f z) (f d) d :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 d)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hs : ContDiff ℝ ∞ (fun d => ∫ z in 0..d, f z) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun d => (hd d).differentiableAt, ?_⟩
    have hder : deriv (fun d => ∫ z in 0..d, f z) = f := funext (fun d => (hd d).deriv)
    rw [hder]
    exact hf
  -- Reflection reverses the orientation of the integration interval.
  have ho : Function.Odd (fun d => ∫ z in 0..d, f z) := by
    intro d
    calc
      (∫ z in 0..-d, f z) = -(∫ z in -d..0, f z) := intervalIntegral.integral_symm _ _
      _ = -(∫ z in 0..d, f (-z)) := by
        rw [intervalIntegral.integral_comp_neg, neg_zero]
      _ = -(∫ z in 0..d, f z) := by
        rw [show (fun z => f (-z)) = f from funext he]
  -- Evenness puts exactly half the mass on the positive half-line.
  have habs : (fun x => f |x|) = f := by
    funext x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, he]
  have hhalf : (∫ x in Ioi 0, f x) = 1 / 2 := by
    have hh := integral_comp_abs (f := f)
    rw [habs, hm] at hh
    linarith only [hh]
  have hp (d : ℝ) (hd0 : 0 ≤ d) : 0 ≤ ∫ z in 0..d, f z :=
    intervalIntegral.integral_nonneg_of_forall hd0 hn
  have hb (d : ℝ) (hd0 : 0 ≤ d) : (∫ z in 0..d, f z) ≤ 1 / 2 := by
    rw [intervalIntegral.integral_of_le hd0, ← hhalf]
    exact setIntegral_mono_set hi.integrableOn (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall (fun x hx => hx.1))
  have hbabs (d : ℝ) : |∫ z in 0..d, f z| ≤ 1 / 2 := by
    rcases le_total 0 d with hd0 | hd0
    · rw [abs_of_nonneg (hp d hd0)]
      exact hb d hd0
    · have hr := ho d
      change (∫ z in 0..-d, f z) = -(∫ z in 0..d, f z) at hr
      calc
        |∫ z in 0..d, f z| = |∫ z in 0..-d, f z| := by rw [hr, abs_neg]
        _ = ∫ z in 0..-d, f z := abs_of_nonneg (hp (-d) (neg_nonneg.mpr hd0))
        _ ≤ 1 / 2 := hb (-d) (neg_nonneg.mpr hd0)
  have hodd := odd_deriv_of_even hf he
  have hz := hodd 0
  rw [neg_zero] at hz
  exact ⟨fun d => hf.continuous.intervalIntegrable 0 d, hs, ho, hd, hbabs,
    hodd, by linarith only [hz]⟩

/-- A nonnegative density supported in a radius K has positive first moment at
most K times its mass; [BI-4.7]. -/
theorem positive_first_moment_le {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) (ht : tsupport f ⊆ Icc (-K) K)
    (hm : (∫ x, f x) = 1) :
    Integrable f ∧ Integrable (fun b : ℝ => b * f b) (volume.restrict (Ioi 0)) ∧
      (∫ b in Ioi 0, b * f b) ≤ K := by
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure ht
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hc
  have hbi : Integrable (fun b : ℝ => b * f b) :=
    (continuous_id.mul hf).integrable_of_hasCompactSupport hc.mul_left
  have hb (b : ℝ) : b * f b ≤ K * f b := by
    by_cases hz : f b = 0
    · simp only [hz, mul_zero, le_refl]
    · exact mul_le_mul_of_nonneg_right (ht (subset_closure hz)).2 (hn b)
  have hmass : (∫ b in Ioi 0, f b) ≤ 1 := by
    rw [← hm]
    exact setIntegral_le_integral hi (Filter.Eventually.of_forall hn)
  refine ⟨hi, hbi.integrableOn, ?_⟩
  calc
    (∫ b in Ioi 0, b * f b) ≤ ∫ b in Ioi 0, K * f b :=
      integral_mono_ae hbi.integrableOn (hi.const_mul K).integrableOn
        (Filter.Eventually.of_forall hb)
    _ = K * ∫ b in Ioi 0, f b := integral_const_mul _ _
    _ ≤ K := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass hK

/-- Rescaling both factors of a real convolution rescales its value by inverse
length; [BI-3.1]. -/
theorem convolution_rescale_real (f : ℝ → ℝ) {e : ℝ} (he : 0 < e) (x : ℝ) :
    ((fun v => e⁻¹ * f (v / e)) ⋆ (fun v => e⁻¹ * f (v / e))) x =
      e⁻¹ * (f ⋆ f) (x / e) := by
  -- Substitute v = eu, leaving one inverse-length factor after the Jacobian.
  change (∫ v, e⁻¹ * f (v / e) * (e⁻¹ * f ((x - v) / e))) = _
  have hfun : (fun v => e⁻¹ * f (v / e) * (e⁻¹ * f ((x - v) / e))) =
      (fun v => (e⁻¹ * e⁻¹) * ((fun u => f u * f (x / e - u)) (v / e))) := by
    funext v
    dsimp only
    rw [sub_div]
    ring
  rw [hfun, integral_const_mul]
  rw [Measure.integral_comp_div (fun u => f u * f (x / e - u)) e,
    abs_of_pos he, smul_eq_mul]
  change (e⁻¹ * e⁻¹) * (e * (∫ u, f u * f (x / e - u))) =
    e⁻¹ * (∫ u, f u * f (x / e - u))
  field_simp

/-- Each derivative of a smooth compactly supported function has a bound chosen
before the positive rescaling parameter; [BI-3.1], [BI-4.4]. -/
theorem rescaled_derivative_bound {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : ℝ), 0 < e → ∀ x : ℝ,
      |iteratedDeriv n (fun v => e⁻¹ * f (v / e)) x| ≤ e⁻¹ ^ (n + 1) * C := by
  -- Every iterated derivative remains continuous and compactly supported.
  have hcn (k : ℕ) : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using hc
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨C, hC⟩ := (hcn n).exists_bound_of_continuous
    (hf.continuous_iteratedDeriv n (by simp))
  refine ⟨C, (norm_nonneg _).trans (hC 0), ?_⟩
  intro e he x
  -- The chain rule supplies one inverse scale for each differentiation.
  have hd : iteratedDeriv n (fun v => e⁻¹ * f (v / e)) x =
      e⁻¹ ^ (n + 1) * iteratedDeriv n f (x / e) := by
    rw [iteratedDeriv_const_mul_field]
    simp only [div_eq_inv_mul]
    rw [iteratedDeriv_comp_const_mul (hf.of_le (by simp)) e⁻¹]
    dsimp only
    rw [pow_succ]
    ring
  rw [hd, abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr he.le) _)]
  exact mul_le_mul_of_nonneg_left (hC (x / e)) (pow_nonneg (inv_nonneg.mpr he.le) _)

/-- A continuous nonnegative function bounded by its value at zero has that
value as its essential supremum; [BI-3.1]. -/
theorem eLpNorm_top_eq_at_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ f 0) :
    (eLpNorm f ∞ volume).toReal = f 0 := by
  have hupper : eLpNormEssSup f volume ≤ ENNReal.ofReal (f 0) :=
    eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall
      (fun x => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hn x)] using hb x))
  have hfinite : eLpNormEssSup f volume ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hupper
  have hae : ∀ᵐ x ∂volume, f x ≤ (eLpNormEssSup f volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    have hh := ENNReal.toReal_mono hfinite hx
    simpa only [toReal_eNorm, Real.norm_eq_abs, abs_of_nonneg (hn x)] using hh
  have hclosed : IsClosed {x | f x ≤ (eLpNormEssSup f volume).toReal} :=
    isClosed_le hf continuous_const
  have hall : ∀ x, f x ≤ (eLpNormEssSup f volume).toReal := by
    have hcl := (Measure.dense_of_ae hae).closure_eq
    rw [hclosed.closure_eq] at hcl
    intro x
    have hx : x ∈ (Set.univ : Set ℝ) := mem_univ x
    rwa [← hcl] at hx
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  exact le_antisymm
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper).trans_eq (ENNReal.toReal_ofReal (hn 0)))
    (hall 0)

/-- Convolution against the signed indicator of an oriented finite interval is
its oriented integral, for both endpoint signs; [BI-7.1]. -/
theorem convolution_oriented_interval {f : ℝ → ℝ} (hf : Continuous f) (y x : ℝ) :
    IntervalIntegrable (fun a => f (x - a)) volume 0 y ∧
    (f ⋆ ((Ioc 0 y).indicator (fun _ => (1 : ℝ)) -
      (Ioc y 0).indicator (fun _ => (1 : ℝ)))) x =
      ∫ a in 0..y, f (x - a) := by
  refine ⟨(hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 y, ?_⟩
  rw [convolution_eq_swap]
  have hfun : (fun a => (ContinuousLinearMap.lsmul ℝ ℝ) (f (x - a))
      (((Ioc 0 y).indicator (fun _ => (1 : ℝ)) -
        (Ioc y 0).indicator (fun _ => (1 : ℝ))) a)) =
      (Ioc 0 y).indicator (fun a => f (x - a)) -
        (Ioc y 0).indicator (fun a => f (x - a)) := by
    funext a
    by_cases hp : a ∈ Ioc 0 y <;> by_cases hn : a ∈ Ioc y 0 <;>
      simp [hp, hn]
  rw [hfun]
  simp only [Pi.sub_def]
  rw [integral_sub, integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioc]
  · rfl
  · exact (hf.comp (continuous_const.sub continuous_id)).integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc
  · exact (hf.comp (continuous_const.sub continuous_id)).integrableOn_Ioc.integrable_indicator
      measurableSet_Ioc

/-- An oriented integral of translates differentiates to its two endpoint
values; [BI-7.1]. -/
theorem hasDerivAt_oriented_translate_integral {f : ℝ → ℝ} (hf : Continuous f) (y x : ℝ) :
    (∀ u, IntervalIntegrable (fun a => f (u - a)) volume 0 y) ∧
    HasDerivAt (fun x => ∫ a in 0..y, f (x - a)) (f x - f (x - y)) x := by
  refine ⟨fun u => (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 y, ?_⟩
  have hd (z : ℝ) := (hf.integral_hasStrictDerivAt 0 z).hasDerivAt
  have heq : (fun x => ∫ a in 0..y, f (x - a)) =
      (fun x => (∫ a in 0..x, f a) - ∫ a in 0..x-y, f a) := by
    funext x
    rw [intervalIntegral.integral_comp_sub_left, sub_zero,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable 0 (x - y)) (hf.intervalIntegrable (x - y) x)]
    ring
  rw [heq]
  simpa only [Pi.sub_def, Function.comp_def, id_eq, mul_one] using
    (hd x).sub ((hd (x - y)).comp x ((hasDerivAt_id x).sub_const y))

/-- The signed interval indicator is supported between its two endpoints;
[BI-7.1]. -/
theorem oriented_indicator_support (y : ℝ) :
    tsupport ((Ioc 0 y).indicator (fun _ => (1 : ℝ)) -
      (Ioc y 0).indicator (fun _ => (1 : ℝ))) ⊆ Icc (min 0 y) (max 0 y) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra h
  apply hx
  have hp : x ∉ Ioc 0 y := fun hx => h
    ⟨min_le_left _ _ |>.trans hx.1.le, hx.2.trans (le_max_right _ _)⟩
  have hn : x ∉ Ioc y 0 := fun hx => h
    ⟨min_le_right _ _ |>.trans hx.1.le, hx.2.trans (le_max_left _ _)⟩
  simp only [Pi.sub_apply, indicator_of_notMem hp, indicator_of_notMem hn, sub_self]

/-- Interval bounds on the two supports add under convolution; [BI-3.1]. -/
theorem convolution_support_interval {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : tsupport f ⊆ Icc a b) (hg : tsupport g ⊆ Icc c d) :
    tsupport (f ⋆ g) ⊆ Icc (a + c) (b + d) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  obtain ⟨u, hu, v, hv, rfl⟩ := support_convolution_subset
    (ContinuousLinearMap.lsmul ℝ ℝ) hx
  exact ⟨add_le_add (hf (subset_closure hu)).1 (hg (subset_closure hv)).1,
    add_le_add (hf (subset_closure hu)).2 (hg (subset_closure hv)).2⟩


/-- The total overlap length of two oriented intervals is the pinned Brownian
covariance; [BI-7.1]. -/
theorem overlap_length_identity (y z : ℝ) :
    max (min y z) 0 + max (-(max y z)) 0 = (|y| + |z| - |y - z|) / 2 := by
  -- Ordering the two endpoints evaluates the overlap and the absolute values.
  rcases le_total y z with hyz | hzy
  · rw [min_eq_left hyz, max_eq_right hyz, abs_of_nonpos (sub_nonpos.mpr hyz)]
    rcases le_total 0 y with hy | hy
    · rw [max_eq_left hy, max_eq_right (by linarith), abs_of_nonneg hy,
        abs_of_nonneg (hy.trans hyz)]
      ring
    · rcases le_total 0 z with hz | hz
      · rw [max_eq_right hy, max_eq_right (neg_nonpos.mpr hz),
          abs_of_nonpos hy, abs_of_nonneg hz]
        ring
      · rw [max_eq_right hy, max_eq_left (neg_nonneg.mpr hz),
          abs_of_nonpos hy, abs_of_nonpos hz]
        ring
  · rw [min_eq_right hzy, max_eq_left hzy, abs_of_nonneg (sub_nonneg.mpr hzy)]
    rcases le_total 0 z with hz | hz
    · rw [max_eq_left hz, max_eq_right (by linarith), abs_of_nonneg hz,
        abs_of_nonneg (hz.trans hzy)]
      ring
    · rcases le_total 0 y with hy | hy
      · rw [max_eq_right hz, max_eq_right (neg_nonpos.mpr hy),
          abs_of_nonpos hz, abs_of_nonneg hy]
        ring
      · rw [max_eq_right hz, max_eq_left (neg_nonneg.mpr hy),
          abs_of_nonpos hz, abs_of_nonpos hy]
        ring

/-- A Lipschitz derivative gives a quadratic first-order Taylor remainder;
[BI-3.1]. -/
theorem taylor_bound_of_deriv_lipschitz {f g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hl : ∀ a b, ‖g b - g a‖ ≤ C * ‖b - a‖) (a b : ℝ) :
    ‖f b - f a - (b - a) * g a‖ ≤ C * ‖b - a‖ ^ 2 := by
  have h := (convex_segment a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => f t - f a - (t - a) * g a) (f' := fun t => g t - g a)
    (fun t _ => by simpa only [Pi.sub_def, id_eq, one_mul] using
      (((hd t).sub_const (f a)).sub (((hasDerivAt_id t).sub_const a).mul_const (g
        a))).hasDerivWithinAt (s := segment ℝ a b))
    (fun t ht => (hl a t).trans (mul_le_mul_of_nonneg_left
      (norm_sub_le_of_mem_segment ht) hC))
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  simpa only [sub_self, zero_mul, sub_zero, mul_assoc, pow_two] using h

/-- A quadratic remainder dominated by one finite-measure indicator proves an
L² derivative; [BI-3.1]. -/
theorem hasDerivAt_L2_of_compact_taylor (F : ℝ → Lp ℝ 2 (volume : Measure ℝ))
    (D : Lp ℝ 2 (volume : Measure ℝ)) (y C : ℝ) (K : Set ℝ) (hK : IsCompact K)
    (hb : ∀ᶠ t in 𝓝 y, ∀ᵐ x ∂volume,
      ‖(F t - F y - (t - y) • D) x‖ ≤
        C * ‖t - y‖ ^ 2 * K.indicator (fun _ => (1 : ℝ)) x) :
    HasDerivAt F D y :=
  hasDerivAt_L2_of_finite_indicator volume F D y C K hK.measurableSet hK.measure_lt_top hb

private theorem signed_indicator_mul (y z x : ℝ) :
    (((Ioc 0 y).indicator (fun _ => (1 : ℝ)) - (Ioc y 0).indicator (fun _ => (1 : ℝ))) x) * (((Ioc 0
      z).indicator (fun _ => (1 : ℝ)) - (Ioc z 0).indicator (fun _ => (1 : ℝ))) x) =
      (Ioc 0 (min y z)).indicator (fun _ => (1 : ℝ)) x +
        (Ioc (max y z) 0).indicator (fun _ => (1 : ℝ)) x := by
  -- On either half-line the signs agree; on opposite half-lines the product vanishes.
  by_cases hx : 0 < x
  · have hx' : ¬x ≤ 0 := not_le.mpr hx
    by_cases hy : x ≤ y <;> by_cases hz : x ≤ z <;>
      simp [mem_Ioc, hx, hx', hy, hz]
  · have hx' : x ≤ 0 := le_of_not_gt hx
    by_cases hy : y < x <;> by_cases hz : z < x <;>
      simp [mem_Ioc, max_lt_iff, hx, hx', hy, hz]

/-- The inner product of two literal oriented interval representatives is their
signed overlap length; [BI-7.1]. -/
theorem oriented_interval_inner (j : ℝ → ℝ → ℝ)
    (hj : ∀ y, j y = (Ioc 0 y).indicator (fun _ => (1 : ℝ)) -
      (Ioc y 0).indicator (fun _ => (1 : ℝ)))
    (T : ℝ → Lp ℝ 2 (volume : Measure ℝ)) (hT : ∀ y, (T y : ℝ → ℝ) =ᵐ[volume] j y)
    (y z : ℝ) :
    inner ℝ (T y) (T z) =
      (|y| + |z| - |y - z|) / 2 := by
  -- The covariance is the length of the overlap on each half-line.
  have hrep : inner ℝ (T y) (T z) =
      ∫ x, j y x * j z x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT y, hT z] with x hy hz
    simp only [RCLike.inner_apply, conj_trivial]
    change _ * _ = j y x * j z x
    rw [hy, hz]
    exact mul_comm _ _
  have hi (a b : ℝ) : Integrable ((Ioc a b).indicator (fun _ => (1 : ℝ))) :=
    memLp_one_iff_integrable.mp
      (memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne))
  rw [hrep]
  simp_rw [hj, signed_indicator_mul]
  rw [integral_add (hi 0 (min y z)) (hi (max y z) 0),
    integral_indicator_const 1 measurableSet_Ioc, integral_indicator_const 1 measurableSet_Ioc]
  simp only [smul_eq_mul, mul_one, Real.volume_real_Ioc, sub_zero, zero_sub]
  exact overlap_length_identity y z


/-- Pairing a Hilbert-valued primitive with a fixed vector commutes with its
oriented integral; [BI-3.3]. -/
theorem inner_primitive_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : ℝ → E} (hd : ∀ t, HasDerivAt F (G t) t) (h0 : F 0 = 0)
    (w : E) (z : ℝ) (hi : IntervalIntegrable (fun a => inner ℝ w (G a)) volume 0 z) :
    inner ℝ w (F z) = ∫ a in 0..z, inner ℝ w (G a) := by
  have hh (a : ℝ) : HasDerivAt (fun t => inner ℝ w (F t)) (inner ℝ w (G a)) a := by
    simpa only [inner_zero_left, add_zero] using (hasDerivAt_const a w).inner ℝ (hd a)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun a _ => hh a) hi
  simpa only [h0, inner_zero_right, sub_zero] using h.symm

/-- A primitive whose squared-norm derivative is bounded by one has squared
norm bounded by the interval length; [BI-6.1]. -/
theorem norm_sq_primitive_le_abs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F G : ℝ → E} (hd : ∀ t, HasDerivAt F (G t) t) (h0 : F 0 = 0)
    (hb : ∀ t, |inner ℝ (F t) (G t)| ≤ 1 / 2) (y : ℝ) : ‖F y‖ ^ 2 ≤ |y| := by
  have hh := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => ‖F t‖ ^ 2) (f' := fun t => 2 * inner ℝ (F t) (G t)) (C := 1)
    (fun t _ => (hd t).norm_sq.hasDerivWithinAt)
    (fun t _ => by rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]; linarith only [hb t])
    (mem_univ 0) (mem_univ y)
  simpa only [h0, norm_zero, zero_pow two_ne_zero, sub_zero, one_mul,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖F y‖)] using hh





private theorem orientedInterval_inner (y z : ℝ) :
    inner ℝ (orientedIntervalTest y) (orientedIntervalTest z) =
      (|y| + |z| - |y - z|) / 2 :=
  oriented_interval_inner orientedInterval (fun _ => rfl) orientedIntervalTest
    (fun _ => MemLp.coeFn_toLp _) y z

/-- Oriented interval tests have the pinned two-sided Brownian covariance; [BI-7.1]. -/
theorem orientedIntervalTest_properties_provider (y z : ℝ) :
    (orientedIntervalTest y : ℝ → ℝ) =ᵐ[volume] orientedInterval y ∧
    ‖orientedIntervalTest y‖ ^ 2 = |y| ∧
    inner ℝ (orientedIntervalTest y) (orientedIntervalTest z) =
      (|y| + |z| - |y - z|) / 2 := by
  have hnorm := orientedInterval_inner y y
  rw [real_inner_self_eq_norm_sq, sub_self, abs_zero, sub_zero] at hnorm
  exact ⟨MemLp.coeFn_toLp _, by linarith only [hnorm], orientedInterval_inner y z⟩

end GaussianAnalysis
