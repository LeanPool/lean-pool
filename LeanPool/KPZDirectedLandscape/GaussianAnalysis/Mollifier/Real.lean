/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.TestsMemLp
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.SlopeTest
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Frozen.BI.A1Mollifier.IntervalTest

public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Mollifier.RealBase
public import LeanPool.KPZDirectedLandscape.GaussianAnalysis.Operators.WeightedConvolution
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Even real mollifiers and oriented interval tests

General real mollifiers and spatial tests for the labels [BI-3.1] and [BI-7.1].
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Convolution Topology ENNReal ContDiff

namespace GaussianAnalysis

namespace RealMollifier

variable (φ : RealMollifier) (ε : {a : ℝ // 0 < a})

/-- The `L²` tests represent their literal spatial formulas; [BI-3.1]. -/
theorem tests_coeFn_provider (y : ℝ) :
    (φ.slopeTest ε y : ℝ → ℝ) =ᵐ[volume]
      (fun v => φ.rescale ε (y - v)) ∧
    (φ.intervalTest ε y : ℝ → ℝ) =ᵐ[volume]
      φ.intervalFunction ε y :=
  ⟨MemLp.coeFn_toLp _, MemLp.coeFn_toLp _⟩

/-- Rescaling preserves smoothness, parity, nonnegativity and mass; [BI-3.1]. -/
theorem rescale_properties_provider :
    ContDiff ℝ ∞ (φ.rescale ε) ∧
    Function.Even (φ.rescale ε) ∧
    (∀ x, 0 ≤ φ.rescale ε x) ∧
    tsupport (φ.rescale ε) ⊆
      Icc (-(φ.radius * (ε : ℝ))) (φ.radius * (ε : ℝ)) ∧
    Integrable (φ.rescale ε) ∧
    (∫ x, φ.rescale ε x) = 1 := by
  -- Scaling is smooth and preserves parity and positivity.
  have hs : ContDiff ℝ ∞ (φ.rescale ε) :=
    contDiff_const.mul (φ.smooth.comp (contDiff_id.div_const (ε : ℝ)))
  have he : Function.Even (φ.rescale ε) := by
    intro x
    simp only [rescale, neg_div]
    rw [φ.even]
  have hn (x : ℝ) : 0 ≤ φ.rescale ε x :=
    mul_nonneg (inv_nonneg.mpr ε.property.le) (φ.nonneg _)
  -- The support radius scales by the same positive factor.
  have ht : tsupport (φ.rescale ε) ⊆
      Icc (-(φ.radius * (ε : ℝ))) (φ.radius * (ε : ℝ)) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hne : φ.toFun (x / (ε : ℝ)) ≠ 0 :=
      (mul_ne_zero_iff.mp (show φ.rescale ε x ≠ 0 from hx)).2
    have hb := φ.support_subset (subset_closure hne)
    exact ⟨by simpa only [neg_mul] using (le_div_iff₀ ε.property).mp hb.1,
      (div_le_iff₀ ε.property).mp hb.2⟩
  have hi : Integrable (φ.rescale ε) := (rescale_continuous φ ε).integrable_of_hasCompactSupport
    (rescale_compactSupport φ ε)
  -- Change variables x = εv in the mass integral.
  have hm : (∫ x, φ.rescale ε x) = 1 := by
    simp only [rescale, integral_const_mul, Measure.integral_comp_div,
      abs_of_pos ε.property, smul_eq_mul, φ.integral_eq_one, mul_one,
      inv_mul_cancel₀ ε.property.ne']
  exact ⟨hs, he, hn, ht, hi, hm⟩

/-- All defining scalar convolution integrands are integrable; [BI-3.1]. -/
theorem convolution_exists_provider :
    ConvolutionExists φ.toFun φ.toFun
      (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
    ConvolutionExists (φ.rescale ε) (φ.rescale ε)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume ∧
    ∀ y : ℝ, ConvolutionExists (φ.rescale ε) (orientedInterval y)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
  -- Compact support of the smooth factor permits convolution with locally integrable data.
  have hb := (compactSupport φ).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.smooth.continuous φ.integrable.locallyIntegrable
  have hr := (rescale_compactSupport φ ε).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (rescale_continuous φ ε)
    (rescale_properties_provider φ ε).2.2.2.2.1.locallyIntegrable
  have hj (y : ℝ) : Integrable (orientedInterval y) := by
    have hp : MemLp ((Ioc 0 y).indicator (fun _ => (1 : ℝ))) 1 volume :=
      memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
    have hn : MemLp ((Ioc y 0).indicator (fun _ => (1 : ℝ))) 1 volume :=
      memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
    exact memLp_one_iff_integrable.mp (hp.sub hn)
  exact ⟨hb, hr, fun y => (rescale_compactSupport φ ε).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (rescale_continuous φ ε) (hj y).locallyIntegrable⟩

end RealMollifier

/-- A normalized Mathlib bump supplies a mollifier of any positive radius; [BI-3.1]. -/
theorem exists_realMollifier_provider (a : ℝ) (ha : 0 < a) :
    ∃ φ : RealMollifier, φ.radius = a := by
  -- A radial bump centered at zero is even; normalize its mass.
  let f : ContDiffBump (0 : ℝ) := ⟨a / 2, a, by positivity, by linarith⟩
  refine ⟨⟨f.normed volume, a, ha, f.contDiff_normed,
    f.normed_neg, f.nonneg_normed, ?_, f.integrable_normed, f.integral_normed⟩, rfl⟩
  rw [f.tsupport_normed_eq]
  intro x hx
  change dist x 0 ≤ a at hx
  exact abs_le.mp (by simpa only [Real.dist_eq, sub_zero] using hx)

namespace RealMollifier
variable (φ : RealMollifier) (ε : {a : ℝ // 0 < a})

/-- The autocorrelation is a smooth even probability density; [BI-3.1], [BI-4.7]. -/
theorem covariance_properties_provider :
    ContDiff ℝ ∞ (φ.covariance ε) ∧
    Function.Even (φ.covariance ε) ∧
    (∀ x, 0 ≤ φ.covariance ε x) ∧
    tsupport (φ.covariance ε) ⊆
      Icc (-(2 * φ.radius * (ε : ℝ))) (2 * φ.radius * (ε : ℝ)) ∧
    Integrable (φ.covariance ε) ∧
    (∫ x, φ.covariance ε x) = 1 ∧
    0 < φ.covariance ε 0 := by
  obtain ⟨hs, he, hn, ht, hi, hm⟩ := rescale_properties_provider φ ε
  -- Smoothness and parity pass through convolution.
  have hcs := rescale_compactSupport φ ε
  have hsm : ContDiff ℝ ∞ (φ.covariance ε) :=
    hcs.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hs hi.locallyIntegrable
  have hev : Function.Even (φ.covariance ε) := fun x =>
    convolution_neg_of_neg_eq (ContinuousLinearMap.lsmul ℝ ℝ)
      (Filter.Eventually.of_forall he) (Filter.Eventually.of_forall he)
  have hnn (x : ℝ) : 0 ≤ φ.covariance ε x :=
    integral_nonneg (fun v => mul_nonneg (hn v) (hn (x - v)))
  -- Supports add, so the autocorrelation has twice the rescaled support radius.
  have hts : tsupport (φ.covariance ε) ⊆
      Icc (-(2 * φ.radius * (ε : ℝ))) (2 * φ.radius * (ε : ℝ)) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := support_convolution_subset
      (ContinuousLinearMap.lsmul ℝ ℝ) hx
    have hu' := ht (subset_closure hu)
    have hv' := ht (subset_closure hv)
    constructor <;> linarith only [hu'.1, hu'.2, hv'.1, hv'.2]
  have hint : Integrable (φ.covariance ε) :=
    hi.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi
  have hmass : (∫ x, φ.covariance ε x) = 1 := by
    change (∫ x, (φ.rescale ε ⋆ φ.rescale ε) x) = 1
    rw [integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hi hi, hm]
    exact one_mul 1
  -- At zero the even autocorrelation is the integral of the square of the density.
  have hzero : φ.covariance ε 0 = ∫ x, φ.rescale ε x * φ.rescale ε x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => by
      change φ.rescale ε x * φ.rescale ε (0 - x) = _
      rw [zero_sub, he])
  obtain ⟨x, hx⟩ : ∃ x, φ.rescale ε x ≠ 0 := by
    by_contra! hall
    have hf : φ.rescale ε = fun _ => 0 := funext hall
    rw [hf, integral_zero] at hm
    exact zero_ne_one hm
  have hpos : 0 < φ.covariance ε 0 := by
    rw [hzero]
    exact (hs.continuous.mul hs.continuous).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hcs.mul_right) (fun x => mul_self_nonneg _) (mul_ne_zero hx hx)
  exact ⟨hsm, hev, hnn, hts, hint, hmass, hpos⟩

/-- Spatial translation of the rescaled slope test is smooth in L²; [BI-3.1]. -/
theorem contDiff_slopeTest : ContDiff ℝ ∞ (φ.slopeTest ε) :=
  contDiff_reflectedTranslateL2 (rescale_properties_provider φ ε).1
    (rescale_compactSupport φ ε)

end RealMollifier
namespace RealMollifier
variable (φ : RealMollifier) (ε : {a : ℝ // 0 < a})

/-- The translated slope covariance is the autocorrelation; [BI-3.1]. -/
theorem slope_contraction_provider (w z : ℝ) :
    Integrable (fun v => φ.rescale ε (w - v) * φ.rescale ε (z - v)) ∧
    (∫ v, φ.rescale ε (w - v) * φ.rescale ε (z - v)) =
      φ.covariance ε (z - w) ∧
    inner ℝ (φ.slopeTest ε w) (φ.slopeTest ε z) =
      φ.covariance ε (z - w) := by
  -- Hölder gives integrability of the two spatial L² representatives.
  have hi : Integrable (fun v => φ.rescale ε (w - v) * φ.rescale ε (z - v)) :=
    (φ.tests_memLp ε w).1.integrable_mul (φ.tests_memLp ε z).1
  -- Translation by w and evenness identify the scalar integral with convolution.
  have he := (rescale_properties_provider φ ε).2.1
  have hconv : (∫ v, φ.rescale ε (w - v) * φ.rescale ε (z - v)) =
      φ.covariance ε (z - w) := by
    rw [← integral_add_left_eq_self (fun v =>
      φ.rescale ε (w - v) * φ.rescale ε (z - v)) w]
    apply integral_congr_ae
    filter_upwards with v
    change φ.rescale ε (w - (w + v)) * φ.rescale ε (z - (w + v)) =
      φ.rescale ε v * φ.rescale ε ((z - w) - v)
    rw [show w - (w + v) = -v by ring, he,
      show z - (w + v) = z - w - v by ring]
  -- The L² inner product agrees with the same scalar integral.
  have hinner : inner ℝ (φ.slopeTest ε w) (φ.slopeTest ε z) =
      ∫ v, φ.rescale ε (w - v) * φ.rescale ε (z - v) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(tests_coeFn_provider φ ε w).1,
      (tests_coeFn_provider φ ε z).1] with v hw hz
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hw, hz]
    exact mul_comm _ _
  exact ⟨hi, hconv, hinner.trans hconv⟩

/-- The covariance primitive is smooth, odd and bounded by one half;
its derivative is the covariance density; [BI-3.1], [BI-3.3]. -/
theorem covariancePrimitive_properties_provider :
    (∀ d, IntervalIntegrable (φ.covariance ε) volume 0 d) ∧
    ContDiff ℝ ∞ (φ.covariancePrimitive ε) ∧
    Function.Odd (φ.covariancePrimitive ε) ∧
    (∀ d, HasDerivAt (φ.covariancePrimitive ε) (φ.covariance ε d) d) ∧
    (∀ d, |φ.covariancePrimitive ε d| ≤ 1 / 2) ∧
    Function.Odd (deriv (φ.covariance ε)) ∧
    deriv (φ.covariance ε) 0 = 0 := by
  obtain ⟨hs, he, hn, _, hi, hm, _⟩ := covariance_properties_provider φ ε
  exact even_probability_primitive hs he hn hi hm

/-- Differentiating the first translated slope introduces the orientation sign;
[BI-3.1]. -/
theorem slope_derivative_contraction_provider (w z : ℝ) :
    Integrable (fun v =>
      deriv (φ.rescale ε) (w - v) * φ.rescale ε (z - v)) ∧
    (∫ v, deriv (φ.rescale ε) (w - v) * φ.rescale ε (z - v)) =
      -deriv (φ.covariance ε) (z - w) := by
  have hs := (rescale_properties_provider φ ε).1
  have hc := rescale_compactSupport φ ε
  have hdc := hs.continuous_deriv (by simp)
  -- The differentiated density still has compact support and belongs to L².
  have hdm : MemLp (fun v => deriv (φ.rescale ε) (w - v)) 2 volume :=
    (hdc.comp (continuous_const.sub continuous_id)).memLp_of_hasCompactSupport
      (hc.deriv.comp_homeomorph (Homeomorph.subLeft w))
  have hi : Integrable (fun v =>
      deriv (φ.rescale ε) (w - v) * φ.rescale ε (z - v)) :=
    hdm.integrable_mul (φ.tests_memLp ε z).1
  -- Differentiating convolution in its first factor identifies the covariance derivative.
  have hd := hc.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hs.of_le (by simp)) (rescale_properties_provider φ ε).2.2.2.2.1.locallyIntegrable (z - w)
  have ho := odd_deriv_of_even hs (rescale_properties_provider φ ε).2.1
  refine ⟨hi, ?_⟩
  rw [← integral_add_left_eq_self (fun v =>
    deriv (φ.rescale ε) (w - v) * φ.rescale ε (z - v)) w]
  calc
    (∫ v, deriv (φ.rescale ε) (w - (w + v)) * φ.rescale ε (z - (w + v))) =
        ∫ v, -(deriv (φ.rescale ε) v * φ.rescale ε (z - w - v)) := by
      apply integral_congr_ae
      filter_upwards with v
      rw [show w - (w + v) = -v by ring, ho v,
        show z - (w + v) = z - w - v by ring, neg_mul]
    _ = -deriv (φ.covariance ε) (z - w) := by
      rw [integral_neg]
      exact congrArg Neg.neg hd.deriv.symm

/-- Autocorrelation attains its maximum at zero, and its positive first moment
has the support-scale bound used before meeting; [BI-4.7]. -/
theorem covariance_estimates_provider :
    (∀ x, φ.covariance ε x ≤ φ.covariance ε 0 ∧
      φ.covariance ε x ^ 2 ≤
        φ.covariance ε 0 * φ.covariance ε x) ∧
    Integrable (fun b : ℝ => b * φ.covariance ε b)
      (volume.restrict (Ioi 0)) ∧
    (∫ b in Ioi 0, b * φ.covariance ε b) ≤
      2 * φ.radius * (ε : ℝ) := by
  obtain ⟨hs, _, hn, ht, _, hm, _⟩ := covariance_properties_provider φ ε
  -- All translates have the same squared L² norm, the zero autocorrelation.
  have hnorm (x : ℝ) : ‖φ.slopeTest ε x‖ ^ 2 = φ.covariance ε 0 := by
    have h := (slope_contraction_provider φ ε x x).2.2
    simpa only [real_inner_self_eq_norm_sq, sub_self] using h
  have heq (x : ℝ) : ‖φ.slopeTest ε x‖ = ‖φ.slopeTest ε 0‖ := by
    nlinarith only [hnorm x, hnorm 0, norm_nonneg (φ.slopeTest ε x),
      norm_nonneg (φ.slopeTest ε 0)]
  -- Cauchy–Schwarz bounds every correlation by the squared norm at zero.
  have hmax (x : ℝ) : φ.covariance ε x ≤ φ.covariance ε 0 := by
    have h := real_inner_le_norm (φ.slopeTest ε 0) (φ.slopeTest ε x)
    rw [(slope_contraction_provider φ ε 0 x).2.2, sub_zero, heq x] at h
    nlinarith only [h, hnorm 0]
  have hmoment := positive_first_moment_le
    (mul_nonneg (mul_nonneg (by norm_num) φ.radius_pos.le) ε.property.le) hs.continuous hn ht hm
  exact ⟨fun x => ⟨hmax x, by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right (hmax x) (hn x)⟩, hmoment.2⟩

/-- Rescaling the primitive changes only its argument; [BI-3.1]. -/
theorem covariancePrimitive_scaling_provider (d : ℝ) :
    IntervalIntegrable (φ.toFun ⋆ φ.toFun) volume 0 (d / (ε : ℝ)) ∧
    φ.covariancePrimitive ε d =
      ∫ v in 0..(d / (ε : ℝ)), (φ.toFun ⋆ φ.toFun) v := by
  have hb : ContDiff ℝ ∞ (φ.toFun ⋆ φ.toFun) :=
    (compactSupport φ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.smooth φ.integrable.locallyIntegrable
  have hscale : φ.covariance ε = fun x =>
      (ε : ℝ)⁻¹ * (φ.toFun ⋆ φ.toFun) (x / (ε : ℝ)) :=
    funext (convolution_rescale_real φ.toFun ε.property)
  refine ⟨hb.continuous.intervalIntegrable 0 _, ?_⟩
  unfold covariancePrimitive
  rw [hscale, intervalIntegral.integral_const_mul]
  simpa only [zero_div, smul_eq_mul] using
    intervalIntegral.inv_smul_integral_comp_div (φ.toFun ⋆ φ.toFun) (a := 0) (b := d) (ε : ℝ)

/-- Bounds for every spatial derivative have constants chosen before the scale;
[BI-3.1], [BI-4.4]. -/
theorem derivative_bounds_provider (n : ℕ) :
    ∃ Cφ CR : ℝ, 0 ≤ Cφ ∧ 0 ≤ CR ∧
      ∀ (δ : {a : ℝ // 0 < a}) (x : ℝ),
        |iteratedDeriv n (φ.rescale δ) x| ≤
          ((δ : ℝ)⁻¹) ^ (n + 1) * Cφ ∧
        |iteratedDeriv n (φ.covariance δ) x| ≤
          ((δ : ℝ)⁻¹) ^ (n + 1) * CR := by
  have hb : ContDiff ℝ ∞ (φ.toFun ⋆ φ.toFun) :=
    (compactSupport φ).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.smooth φ.integrable.locallyIntegrable
  have hc : HasCompactSupport (φ.toFun ⋆ φ.toFun) :=
    (compactSupport φ).convolution (ContinuousLinearMap.lsmul ℝ ℝ) (compactSupport φ)
  obtain ⟨Cφ, hCφ, hφ⟩ := rescaled_derivative_bound φ.smooth (compactSupport φ) n
  obtain ⟨CR, hCR, hR⟩ := rescaled_derivative_bound hb hc n
  refine ⟨Cφ, CR, hCφ, hCR, fun δ x => ⟨hφ δ δ.property x, ?_⟩⟩
  have hscale : φ.covariance δ = fun x =>
      (δ : ℝ)⁻¹ * (φ.toFun ⋆ φ.toFun) (x / (δ : ℝ)) :=
    funext (convolution_rescale_real φ.toFun δ.property)
  rw [hscale]
  exact hR δ δ.property x

/-- Autocorrelation rescales with inverse length, including its uniform norm; [BI-3.1]. -/
theorem covariance_scaling_provider :
    MemLp (φ.toFun ⋆ φ.toFun) ∞ volume ∧
    MemLp (φ.covariance ε) ∞ volume ∧
    (∀ x, φ.covariance ε x =
      (ε : ℝ)⁻¹ * (φ.toFun ⋆ φ.toFun) (x / (ε : ℝ))) ∧
    (eLpNorm (φ.covariance ε) ∞ volume).toReal =
      (ε : ℝ)⁻¹ * (eLpNorm (φ.toFun ⋆ φ.toFun) ∞ volume).toReal := by
  let oneScale : {a : ℝ // 0 < a} := ⟨1, zero_lt_one⟩
  have hone : φ.covariance oneScale = φ.toFun ⋆ φ.toFun := by
    have hr : φ.rescale oneScale = φ.toFun := by
      funext x
      simp only [rescale, oneScale, inv_one, div_one, one_mul]
    change φ.rescale oneScale ⋆ φ.rescale oneScale = _
    rw [hr]
  have hp := covariance_properties_provider φ ε
  have hp1 := covariance_properties_provider φ oneScale
  have hc : HasCompactSupport (φ.toFun ⋆ φ.toFun) :=
    (compactSupport φ).convolution (ContinuousLinearMap.lsmul ℝ ℝ) (compactSupport φ)
  have hs (x : ℝ) : φ.covariance ε x =
      (ε : ℝ)⁻¹ * (φ.toFun ⋆ φ.toFun) (x / (ε : ℝ)) :=
    convolution_rescale_real φ.toFun ε.property x
  refine ⟨((by rw [← hone]; exact hp1.1.continuous : Continuous (φ.toFun ⋆
    φ.toFun)).memLp_of_hasCompactSupport hc),
    hp.1.continuous.memLp_of_hasCompactSupport
      ((rescale_compactSupport φ ε).convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (rescale_compactSupport φ ε)), hs, ?_⟩
  -- Both uniform norms are the autocorrelation at zero.
  rw [eLpNorm_top_eq_at_zero hp.1.continuous hp.2.2.1
    (fun x => (covariance_estimates_provider φ ε).1 x |>.1)]
  rw [← hone, eLpNorm_top_eq_at_zero hp1.1.continuous hp1.2.2.1
    (fun x => (covariance_estimates_provider φ oneScale).1 x |>.1), hone]
  simpa only [zero_div] using hs 0

/-- Mollified oriented intervals are smooth compactly supported tests,
with the same formulas for positive and negative endpoints; [BI-7.1]. -/
theorem intervalFunction_properties_provider (y : ℝ) :
    ContDiff ℝ ∞ (φ.intervalFunction ε y) ∧
    tsupport (φ.intervalFunction ε y) ⊆
      Icc (min 0 y - φ.radius * (ε : ℝ))
        (max 0 y + φ.radius * (ε : ℝ)) ∧
    (∀ x, IntervalIntegrable (fun a => φ.rescale ε (x - a)) volume 0 y ∧
      φ.intervalFunction ε y x =
        ∫ a in 0..y, φ.rescale ε (x - a)) ∧
    ∀ x, HasDerivAt (φ.intervalFunction ε y)
      (φ.rescale ε x - φ.rescale ε (x - y)) x := by
  have hf := (rescale_properties_provider φ ε).1
  have hj : LocallyIntegrable (orientedInterval y) := by
    have h (a b : ℝ) : MemLp ((Ioc a b).indicator (fun _ => (1 : ℝ))) 1 volume :=
      memLp_indicator_const 1 measurableSet_Ioc.nullMeasurableSet 1 (Or.inr measure_Ioc_lt_top.ne)
    exact (memLp_one_iff_integrable.mp ((h 0 y).sub (h y 0))).locallyIntegrable
  have hformula (x : ℝ) : φ.intervalFunction ε y x = ∫ a in 0..y, φ.rescale ε (x - a) :=
    (convolution_oriented_interval hf.continuous y x).2
  have ht := convolution_support_interval (rescale_properties_provider φ ε).2.2.2.1
    (oriented_indicator_support y)
  refine ⟨(rescale_compactSupport φ ε).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hf hj, ?_, fun x =>
      ⟨(hf.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 y,
        hformula x⟩, ?_⟩
  · convert ht using 1 <;> congr 1 <;> ring
  · intro x
    rw [show φ.intervalFunction ε y = (fun x => ∫ a in 0..y, φ.rescale ε (x - a))
      from funext hformula]
    exact (hasDerivAt_oriented_translate_integral hf.continuous y x).2

private theorem intervalTest_hasDeriv (y : ℝ) :
    HasDerivAt (φ.intervalTest ε) (φ.slopeTest ε y) y := by
  obtain ⟨hs, he, _, ht, _, _⟩ := rescale_properties_provider φ ε
  obtain ⟨C, hC⟩ := (rescale_compactSupport φ ε).deriv.exists_bound_of_continuous
    (hs.continuous_deriv (by simp))
  have hC0 := (norm_nonneg _).trans (hC 0)
  have hl (a b x : ℝ) : ‖φ.rescale ε (b - x) - φ.rescale ε (a - x)‖ ≤ C * ‖b - a‖ := by
    have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hs.differentiable (by simp) u) (fun u _ => hC u)
      (mem_univ (a - x)) (mem_univ (b - x))
    simpa only [sub_sub_sub_cancel_right] using h
  have hd (t x : ℝ) : HasDerivAt (fun t => φ.intervalFunction ε t x)
      (φ.rescale ε (t - x)) t := by
    have hc : Continuous (fun a : ℝ => φ.rescale ε (x - a)) :=
      hs.continuous.comp (continuous_const.sub continuous_id)
    have hh : HasDerivAt (fun u => ∫ a in 0..u, φ.rescale ε (x - a))
        (φ.rescale ε (x - t)) t := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
    rw [show φ.rescale ε (x - t) = φ.rescale ε (t - x) by
      rw [show x - t = -(t - x) by ring, he]] at hh
    rw [show (fun t => φ.intervalFunction ε t x) =
      (fun t => ∫ a in 0..t, φ.rescale ε (x - a)) from
        funext (fun t => (intervalFunction_properties_provider φ ε t).2.2.1 x |>.2)]
    exact hh
  let K := Icc (min 0 (y - 1) - φ.radius * (ε : ℝ))
    (max 0 (y + 1) + φ.radius * (ε : ℝ))
  have hsupport (t : ℝ) (ht : t ∈ Icc (y - 1) (y + 1)) :
      tsupport (φ.intervalFunction ε t) ⊆ K := by
    intro x hx
    have hh := (intervalFunction_properties_provider φ ε t).2.1 hx
    exact ⟨(sub_le_sub_right (min_le_min le_rfl ht.1) _).trans hh.1,
      hh.2.trans (add_le_add (max_le_max le_rfl ht.2) le_rfl)⟩
  apply hasDerivAt_L2_of_compact_taylor (φ.intervalTest ε) (φ.slopeTest ε y) y C K isCompact_Icc
  filter_upwards [Ioo_mem_nhds (by linarith : y - 1 < y) (by linarith : y < y + 1)] with t ht'
  have ht' : t ∈ Icc (y - 1) (y + 1) := ⟨ht'.1.le, ht'.2.le⟩
  filter_upwards [Lp.coeFn_sub (φ.intervalTest ε t - φ.intervalTest ε y) ((t - y) • φ.slopeTest ε
    y),
    Lp.coeFn_sub (φ.intervalTest ε t) (φ.intervalTest ε y), Lp.coeFn_smul (t - y) (φ.slopeTest ε y),
    (tests_coeFn_provider φ ε t).2, (tests_coeFn_provider φ ε y).2,
    (tests_coeFn_provider φ ε y).1] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, h6, smul_eq_mul]
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx, mul_one]
    exact taylor_bound_of_deriv_lipschitz hC0 (fun t => hd t x) (fun a b => hl a b x) y t
  · have hz (u : ℝ) (hu : u ∈ Icc (y - 1) (y + 1)) : φ.intervalFunction ε u x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport u hu h))
    have hdz : φ.rescale ε (y - x) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      have hb := ht h
      apply hx
      have hmin := min_le_right (0 : ℝ) (y - 1)
      have hmax := le_max_right (0 : ℝ) (y + 1)
      constructor <;> linarith only [hb.1, hb.2, hmin, hmax]
    rw [indicator_of_notMem hx, hz t ht', hz y ⟨by linarith, by linarith⟩, hdz]
    simp only [sub_self, mul_zero, norm_zero, le_refl]

private theorem intervalTest_zero : φ.intervalTest ε 0 = 0 := by
  apply Lp.ext
  filter_upwards [(tests_coeFn_provider φ ε 0).2, Lp.coeFn_zero ℝ 2 volume] with x hx h0
  calc
    (φ.intervalTest ε 0 : ℝ → ℝ) x = φ.intervalFunction ε 0 x := hx
    _ = 0 := by
      rw [(intervalFunction_properties_provider φ ε 0).2.2.1 x |>.2]
      exact intervalIntegral.integral_same
    _ = (0 : Lp ℝ 2 (volume : Measure ℝ)) x := h0.symm

/-- The slope–interval contraction is an oriented covariance integral bounded
by one; [BI-3.3], [BI-4.4]. -/
theorem slope_interval_contraction_provider (w z : ℝ) :
    IntervalIntegrable (fun a => φ.covariance ε (w - a)) volume 0 z ∧
    inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z) =
      (∫ a in 0..z, φ.covariance ε (w - a)) ∧
    inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z) =
      φ.covariancePrimitive ε w + φ.covariancePrimitive ε (z - w) ∧
    |inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z)| ≤ 1 := by
  have hp := covariance_properties_provider φ ε
  have hr := covariancePrimitive_properties_provider φ ε
  have hi : IntervalIntegrable (fun a => φ.covariance ε (w - a)) volume 0 z :=
    (hp.1.continuous.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 z
  -- Integrate the L² endpoint derivative and the slope–slope contraction.
  have hpair : inner ℝ (φ.slopeTest ε w) (φ.intervalTest ε z) =
      ∫ a in 0..z, φ.covariance ε (w - a) := by
    have hc : Continuous (fun a => inner ℝ (φ.slopeTest ε w) (φ.slopeTest ε a)) :=
      continuous_const.inner (contDiff_slopeTest φ ε).continuous
    refine (inner_primitive_eq_integral (intervalTest_hasDeriv φ ε)
      (intervalTest_zero φ ε) (φ.slopeTest ε w) z (hc.intervalIntegrable 0 z)).trans ?_
    apply intervalIntegral.integral_congr
    intro a _
    change inner ℝ (φ.slopeTest ε w) (φ.slopeTest ε a) = φ.covariance ε (w - a)
    rw [(slope_contraction_provider φ ε w a).2.2,
      show a - w = -(w - a) by ring, hp.2.1]
  -- Changing variables in the oriented integral gives the sum of the two primitives.
  have hprim : (∫ a in 0..z, φ.covariance ε (w - a)) =
      φ.covariancePrimitive ε w + φ.covariancePrimitive ε (z - w) := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    have hh := intervalIntegral.integral_add_adjacent_intervals (hr.1 (w - z))
      (hp.1.continuous.intervalIntegrable (w - z) w)
    change φ.covariancePrimitive ε (w - z) + (∫ a in (w - z)..w, φ.covariance ε a) =
      φ.covariancePrimitive ε w at hh
    have ho := hr.2.2.1 (z - w)
    have hn : φ.covariancePrimitive ε (w - z) = -φ.covariancePrimitive ε (z - w) := by
      convert ho using 1; congr 1; ring
    linarith only [hh, hn]
  refine ⟨hi, hpair, hpair.trans hprim, ?_⟩
  rw [hpair, hprim]
  exact (abs_add_le _ _).trans (by linarith only [hr.2.2.2.2.1 w, hr.2.2.2.2.1 (z - w)])

/-- Differentiating the interval endpoint gives the slope test, and smoothing
contracts its squared norm; [BI-3.1], [BI-4.4], [BI-6.1]. -/
theorem intervalTest_properties_provider :
    ContDiff ℝ ∞ (φ.intervalTest ε) ∧
    (∀ y, HasDerivAt (φ.intervalTest ε) (φ.slopeTest ε y) y) ∧
    (∀ y, ‖φ.intervalTest ε y‖ ^ 2 ≤ |y|) ∧
    ∀ y, ‖φ.slopeTest ε y‖ ^ 2 = φ.covariance ε 0 := by
  have hd := intervalTest_hasDeriv φ ε
  have hs : ContDiff ℝ ∞ (φ.intervalTest ε) := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun y => (hd y).differentiableAt, ?_⟩
    rw [show deriv (φ.intervalTest ε) = φ.slopeTest ε from funext (fun y => (hd y).deriv)]
    exact contDiff_slopeTest φ ε
  -- Convolution by the nonnegative mass-one mollifier contracts L².
  have hb (y : ℝ) : ‖φ.intervalTest ε y‖ ^ 2 ≤ |y| := by
    obtain ⟨hsm, _he, hn, _ht, hi, hm⟩ := rescale_properties_provider φ ε
    have hconv := convolution_congr (ContinuousLinearMap.lsmul ℝ ℝ)
      (Filter.EventuallyEq.rfl : φ.rescale ε =ᵐ[volume] φ.rescale ε)
      (orientedIntervalTest_properties_provider y y).1
    have hrep : (φ.intervalTest ε y : ℝ → ℝ) =ᵐ[volume]
        φ.rescale ε ⋆ (orientedIntervalTest y : ℝ → ℝ) := by
      rw [hconv]
      exact (tests_coeFn_provider φ ε y).2
    have hnorm := norm_weighted_convolution_le (φ.rescale ε) hsm.continuous.stronglyMeasurable
      hi hn hm (orientedIntervalTest y) (φ.intervalTest ε y) hrep
    calc
      ‖φ.intervalTest ε y‖ ^ 2 ≤ ‖orientedIntervalTest y‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = |y| := (orientedIntervalTest_properties_provider y y).2.1
  refine ⟨hs, hd, hb, ?_⟩
  intro y
  have hh := (slope_contraction_provider φ ε y y).2.2
  simpa only [real_inner_self_eq_norm_sq, sub_self] using hh

end RealMollifier
end GaussianAnalysis
