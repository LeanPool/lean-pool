/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/SteinMethod/NormalEquation/Regularity.lean
-/

public import LeanPool.GaussianFourthMoment.SteinEquation

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Calculus.BumpFunction.SmoothApprox.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Basic

/-!
# A derivative bound for the normal Stein equation with a Lipschitz test function

This file proves that, for an `L`-Lipschitz function `h`, the derivative of the canonical solution
of the normal Stein equation is bounded by `√(2 / π) * L`. The proof represents the solution with a
kernel when `h` is `C¹` and approximates a Lipschitz function by smooth ones.

## Main declarations

* `ProbabilityTheory.abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith`: the derivative
  bound.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped ContDiff NNReal Topology

namespace ProbabilityTheory
/-! ### Kernel Representation and Derivative Bound -/
section GreenKernelRegularity
private lemma pull_gaussianPDFReal_const {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ u in s, f u * gaussianPDFReal 0 1 u) =
      (sqrt (2 * π))⁻¹ * ∫ u in s, f u * exp (-(u ^ 2 / 2)) := by
  simp_rw [TauCeti.Probability.gaussianPDFReal_zero_one, ← integral_const_mul]
  exact setIntegral_congr_fun hs fun _ _ ↦ by ring
private lemma integrable_exp_neg_half_sq : Integrable (fun u : ℝ ↦ exp (-(u ^ 2 / 2))) volume :=
  (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by positivity)).congr
    (ae_of_all _ fun _ ↦ by ring_nf)
private lemma integrable_gaussianReal_iff_exp_neg_half_sq {g : ℝ → ℝ} :
    Integrable g (gaussianReal 0 1) ↔ Integrable (fun u ↦ g u * exp (-(u ^ 2 / 2))) volume := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  have hc : (sqrt (2 * π))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  exact ⟨fun hg ↦ (hg.const_mul (sqrt (2 * π))).congr (ae_of_all _ fun u ↦ by
      simp only [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul]; field_simp [hc]),
    fun hg ↦ (hg.const_mul (sqrt (2 * π))⁻¹).congr (ae_of_all _ fun u ↦ by
      simp only [TauCeti.Probability.gaussianPDFReal_zero_one, smul_eq_mul]; ring)⟩
private lemma hasDerivAt_setIntegral_Iic_of_integrableOn {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn f (Iic (x + 1)) volume) (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ u in Iic y, f u) (f x) x := by
  have hca : ContinuousAt ((Iic (x + 1)).indicator f) x :=
    hcont.congr_of_eventuallyEq (Filter.mem_of_superset (Iio_mem_nhds (lt_add_one x))
      fun w (hw : w < x + 1) ↦ indicator_of_mem (mem_Iic.mpr hw.le) f)
  have hd := (((integrable_indicator_iff measurableSet_Iic).mpr hf).integrableOn
    (s := Ioi (x - 1))).hasDerivAt_integral_Ioi hca (sub_one_lt x)
  rw [indicator_of_mem (mem_Iic.mpr (lt_add_one x).le)] at hd
  refine ((hd.const_sub (∫ w in Iic (x + 1), f w)).congr_of_eventuallyEq ?_).congr_deriv (neg_neg _)
  filter_upwards [Iio_mem_nhds (lt_add_one x)] with s (hs : s < x + 1)
  have h1 := setIntegral_sdiff measurableSet_Iic hf (Iic_subset_Iic.mpr hs.le)
  rw [show Iic (x + 1) \ Iic s = Ioi s ∩ Iic (x + 1) by
    ext w; simp only [Set.mem_sdiff, mem_Iic, not_le, mem_inter_iff, mem_Ioi]; tauto,
    ← setIntegral_indicator measurableSet_Iic] at h1; linarith
private lemma integrable_mul_gaussianPDFReal :
    Integrable (fun u ↦ u * gaussianPDFReal 0 1 u) volume :=
  ((TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).mono' measurable_id.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_rfl))).congr (ae_of_all _ fun _ ↦ by simp [mul_comm])
private lemma tendsto_pow_mul_gaussianPDFReal_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
  have hsq : Tendsto (fun t : ℝ ↦ t ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos
  have h1 : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ n * (sqrt (2 * π))⁻¹ *
      ((t ^ 2 / 2) ^ n * exp (-(t ^ 2 / 2)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
      hsq).const_mul ((2 : ℝ) ^ n * (sqrt (2 * π))⁻¹)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦
      mul_nonneg (pow_nonneg (zero_le_one.trans ht) n) (gaussianPDFReal_nonneg 0 1 t))
    ((eventually_ge_atTop (1 : ℝ)).mono fun t ht ↦ ?_)
  rw [TauCeti.Probability.gaussianPDFReal_zero_one]
  have hpow : t ^ n ≤ (2 : ℝ) ^ n * (t ^ 2 / 2) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n two_ne_zero), ← pow_mul]
    exact pow_le_pow_right₀ ht (by omega)
  exact (mul_le_mul_of_nonneg_right hpow (by positivity)).trans_eq (by ring)
private lemma setIntegral_mul_exp_neg_half_sq (x : ℝ) :
    (∫ u in Iic x, u * exp (-(u ^ 2 / 2))) = -exp (-(x ^ 2 / 2)) ∧
      (∫ u in Ioi x, u * exp (-(u ^ 2 / 2))) = exp (-(x ^ 2 / 2)) := by
  have hc : (sqrt (2 * π))⁻¹ ≠ 0 := inv_ne_zero (sqrt_pos.mpr (by positivity)).ne'
  have h1 := setIntegral_Iic_mul_gaussianPDFReal x
  have h2 := setIntegral_Ioi_mul_gaussianPDFReal x
  rw [pull_gaussianPDFReal_const measurableSet_Iic, TauCeti.Probability.gaussianPDFReal_zero_one]
    at h1
  rw [pull_gaussianPDFReal_const measurableSet_Ioi, TauCeti.Probability.gaussianPDFReal_zero_one]
    at h2
  exact ⟨mul_left_cancel₀ hc (by linarith), mul_left_cancel₀ hc h2⟩
private lemma abs_setIntegral_le_of_le {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : IntegrableOn f s volume) (hg : IntegrableOn g s volume) (hle : ∀ u ∈ s, |f u| ≤ g u) :
    |∫ u in s, f u| ≤ ∫ u in s, g u :=
  (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm f).trans
    (setIntegral_mono_on hf.norm hg hs fun u hu ↦ by rw [Real.norm_eq_abs]; exact hle u hu)
private lemma mul_one_sub_cdf_le_gaussianPDFReal (t : ℝ) :
    t * (1 - cdf (gaussianReal 0 1) t) ≤ gaussianPDFReal 0 1 t := by
  have hsym := TauCeti.Probability.cdf_gaussianReal_zero_one_neg t
  have hm := TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero t
  simp only [zero_sub, NNReal.coe_one, sqrt_one, div_one] at hm
  rw [show 1 - (cdf (gaussianReal 0 1) t : ℝ) = ∫ u in Ioi t, gaussianPDFReal 0 1 u by linarith,
    ← integral_const_mul, ← setIntegral_Ioi_mul_gaussianPDFReal t]
  exact setIntegral_mono_on ((integrable_gaussianPDFReal 0 1).const_mul t).integrableOn
    integrable_mul_gaussianPDFReal.integrableOn measurableSet_Ioi fun u (hu : t < u) ↦
      mul_le_mul_of_nonneg_right hu.le (gaussianPDFReal_nonneg 0 1 u)
private lemma one_sub_cdf_le_gaussianPDFReal {w : ℝ} (hw : 1 ≤ w) :
    1 - (cdf (gaussianReal 0 1) w : ℝ) ≤ gaussianPDFReal 0 1 w := by
  have hnn : 0 ≤ 1 - (cdf (gaussianReal 0 1) w : ℝ) :=
    sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le
  nlinarith [mul_one_sub_cdf_le_gaussianPDFReal w]
private lemma integrableOn_one_sub_cdf_gaussianReal_Ioi (x : ℝ) :
    IntegrableOn (fun w ↦ 1 - (cdf (gaussianReal 0 1) w : ℝ)) (Ioi x) volume := by
  rw [(Ioc_union_Ioi_eq_Ioi (le_max_left x 1)).symm]
  have hc : Continuous (fun w ↦ 1 - (cdf (gaussianReal 0 1) w : ℝ)) :=
    continuous_const.sub (Differentiable.continuous fun w ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt)
  refine IntegrableOn.union hc.integrableOn_Ioc
    ((integrable_gaussianPDFReal 0 1).integrableOn.mono' hc.aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  rw [Real.norm_of_nonneg (sub_nonneg.mpr
    (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le)]
  exact one_sub_cdf_le_gaussianPDFReal ((le_max_right x 1).trans hw.le)
private lemma integrableOn_cdf_gaussianReal_Iic (x : ℝ) :
    IntegrableOn (fun w ↦ (cdf (gaussianReal 0 1) w : ℝ)) (Iic x) volume := by
  rw [show Iic x = Iic (min x (-1)) ∪ Ioc (min x (-1)) x by
    ext w; simp only [mem_Iic, mem_union, mem_Ioc]
    exact ⟨fun hw ↦ (le_or_gt w (min x (-1))).imp id fun hgt ↦ ⟨hgt, hw⟩,
      fun h ↦ h.elim (fun h1 ↦ h1.trans (min_le_left x (-1))) And.right⟩]
  have hc : Continuous (fun w ↦ (cdf (gaussianReal 0 1) w : ℝ)) :=
    Differentiable.continuous fun w ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt
  refine IntegrableOn.union ((integrable_gaussianPDFReal 0 1).integrableOn.mono'
    hc.aestronglyMeasurable ?_) hc.integrableOn_Ioc
  filter_upwards [ae_restrict_mem measurableSet_Iic] with w hw
  rw [Real.norm_of_nonneg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le]
  have h := one_sub_cdf_le_gaussianPDFReal (by linarith [hw.trans (min_le_right x (-1))] : 1 ≤ -w)
  rwa [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, sub_sub_cancel,
    TauCeti.Probability.gaussianPDFReal_zero_neg] at h
private lemma setIntegral_Iic_cdf_gaussianReal (x : ℝ) :
    ∫ w in Iic x, (cdf (gaussianReal 0 1) w : ℝ) =
      x * cdf (gaussianReal 0 1) x + gaussianPDFReal 0 1 x := by
  let P : ℝ → ℝ := fun w ↦ w * cdf (gaussianReal 0 1) w + gaussianPDFReal 0 1 w
  have hP_hd : ∀ w ∈ Iic x, HasDerivAt P (cdf (gaussianReal 0 1) w) w := fun w _ ↦ by
    have hd2 := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 w
    simp only [sub_zero, NNReal.coe_one, div_one] at hd2
    convert ((hasDerivAt_id' w).mul
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w)).add hd2 using 1; ring
  have hcomp : Tendsto (fun t : ℝ ↦ P (-t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ gaussianPDFReal 0 1 (-t)) atTop (𝓝 0) := by
      simp_rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
      simpa using tendsto_pow_mul_gaussianPDFReal_atTop 0
    have h2 : Tendsto (fun t : ℝ ↦ (-t) * cdf (gaussianReal 0 1) (-t)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (tendsto_pow_mul_gaussianPDFReal_atTop 0) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (zero_le_one.trans ht),
        abs_of_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero (-t)), pow_zero,
        one_mul, TauCeti.Probability.cdf_gaussianReal_zero_one_neg]
      exact mul_one_sub_cdf_le_gaussianPDFReal t
    simpa [P] using h2.add h1
  have hlim : Tendsto P atBot (𝓝 0) := by
    simpa [Function.comp_def] using hcomp.comp tendsto_neg_atBot_atTop
  simpa [P] using integral_Iic_of_hasDerivAt_of_tendsto' hP_hd
    (integrableOn_cdf_gaussianReal_Iic x) hlim
private lemma setIntegral_Ioi_one_sub_cdf_gaussianReal (x : ℝ) :
    ∫ w in Ioi x, (1 - (cdf (gaussianReal 0 1) w : ℝ)) =
      gaussianPDFReal 0 1 x - x * (1 - cdf (gaussianReal 0 1) x) := by
  have h := integral_comp_neg_Ioi x (fun w ↦ (cdf (gaussianReal 0 1) w : ℝ))
  rw [funext TauCeti.Probability.cdf_gaussianReal_zero_one_neg] at h
  rw [h, setIntegral_Iic_cdf_gaussianReal (-x), TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.gaussianPDFReal_zero_neg]; ring
private lemma antitone_nonneg_of_tendsto_zero {f f' : ℝ → ℝ}
    (hfd : ∀ t, HasDerivAt f (f' t) t) (hnp : ∀ t, f' t ≤ 0) (hlim : Tendsto f atTop (𝓝 0))
    (x : ℝ) : 0 ≤ f x := by
  have hanti : Antitone f := antitone_of_deriv_nonpos
    (fun t ↦ (hfd t).differentiableAt) fun t ↦ by rw [(hfd t).deriv]; exact hnp t
  exact le_of_tendsto hlim (eventually_atTop.mpr ⟨x, fun s hs ↦ hanti hs⟩)
private lemma tendsto_pow_mul_one_sub_cdf_atTop (n : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ n * (1 - cdf (gaussianReal 0 1) t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_mul_gaussianPDFReal_atTop n)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ mul_nonneg (pow_nonneg ht n)
      (sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero t).le))
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ ht ↦
      mul_le_mul_of_nonneg_left (one_sub_cdf_le_gaussianPDFReal ht)
        (pow_nonneg (zero_le_one.trans ht) n))
private lemma green_coeff_right_nonneg (x : ℝ) :
    0 ≤ (1 + x ^ 2) * (1 - cdf (gaussianReal 0 1) x) - x * gaussianPDFReal 0 1 x := by
  refine antitone_nonneg_of_tendsto_zero
    (f := fun t ↦ (1 + t ^ 2) * (1 - cdf (gaussianReal 0 1) t) - t * gaussianPDFReal 0 1 t)
    (f' := fun t ↦ 2 * (t * (1 - cdf (gaussianReal 0 1) t) - gaussianPDFReal 0 1 t))
    (fun t ↦ ?_) (fun t ↦ by linarith [mul_one_sub_cdf_le_gaussianPDFReal t]) ?_ x
  · have hp := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
    simp only [sub_zero, NNReal.coe_one, div_one] at hp
    have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add 1
    convert (hd1.mul ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub
      1)).sub ((hasDerivAt_id' t).mul hp) using 1; ring
  · have h1 : Tendsto (fun t ↦ (t ^ 0 * (1 - cdf (gaussianReal 0 1) t) +
        t ^ 2 * (1 - cdf (gaussianReal 0 1) t)) - t ^ 1 * gaussianPDFReal 0 1 t) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_one_sub_cdf_atTop 0).add
        (tendsto_pow_mul_one_sub_cdf_atTop 2)).sub (tendsto_pow_mul_gaussianPDFReal_atTop 1)
    exact h1.congr fun _ ↦ by ring
private lemma nonneg_of_deriv_nonneg_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hfd : ∀ t, HasDerivAt f (f' t) t) (hnn : ∀ t ≥ 0, 0 ≤ f' t) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ f t := by
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (Differentiable.continuous fun s ↦ (hfd s).differentiableAt).continuousOn
    (fun s _ ↦ (hfd s).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by rw [interior_Ici] at hs; rw [(hfd s).deriv]; exact hnn s hs.le
  exact hf0 ▸ hm self_mem_Ici ht ht
private lemma exp_neg_taylor_bounds {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ exp (-u) ∧
      exp (-u) ≤ 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 := by
  have h1 : ∀ t ≥ 0, 1 - t ≤ exp (-t) := fun t _ ↦ by linarith [add_one_le_exp (-t)]
  have h2 : ∀ t ≥ 0, exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht ↦ sub_nonneg.mp <|
    nonneg_of_deriv_nonneg_Ici (fun s ↦ 1 - s + s ^ 2 / 2 - exp (-s)) (fun s ↦ -1 + s + exp (-s))
      (by simp) (fun s ↦ by
        convert (((hasDerivAt_id' s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)).sub
          (((hasDerivAt_id' s).fun_neg).exp) using 1; ring) (fun s hs ↦ by linarith [h1 s hs]) ht
  have h3 : ∀ t ≥ 0, 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ exp (-t) := fun t ht ↦ sub_nonneg.mp <|
    nonneg_of_deriv_nonneg_Ici (fun s ↦ exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
      (fun s ↦ 1 - s + s ^ 2 / 2 - exp (-s)) (by simp) (fun s ↦ by
        convert (((hasDerivAt_id' s).fun_neg).exp).sub
          ((((hasDerivAt_id' s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)).sub
            ((hasDerivAt_pow 3 s).div_const 6)) using 1; ring) (fun s hs ↦ by linarith [h2 s hs]) ht
  exact ⟨h3 u hu, sub_nonneg.mp <| nonneg_of_deriv_nonneg_Ici
    (fun s ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24 - exp (-s))
    (fun s ↦ exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) (by simp) (fun s ↦ by
      convert (((((hasDerivAt_id' s).const_sub 1).add ((hasDerivAt_pow 2 s).div_const 2)).sub
        ((hasDerivAt_pow 3 s).div_const 6)).add ((hasDerivAt_pow 4 s).div_const 24)).sub
        (((hasDerivAt_id' s).fun_neg).exp) using 1; ring) (fun s hs ↦ by linarith [h3 s hs]) hu⟩
private lemma poly_bound_case1 {u : ℝ} (hu_nn : 0 ≤ u) (hu_hi : u ≤ 8 / 9) :
    (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 +
        2 * u * (1 - u / 3 + u ^ 2 / 10 - u ^ 3 / 42 + u ^ 4 / 216)) ^ 2 -
      (1 - u + u ^ 2 / 2 - u ^ 3 / 6) ≤ 3.1415 * u := by
  rw [show (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 +
        2 * u * (1 - u / 3 + u ^ 2 / 10 - u ^ 3 / 42 + u ^ 4 / 216)) ^ 2 -
      (1 - u + u ^ 2 / 2 - u ^ 3 / 6) =
      (3 + (u / 6 - u ^ 2 / 10) + 26 / 315 * u ^ 3 - 17 / 3780 * u ^ 4 +
        817 / 37800 * u ^ 5 - 79 / 22680 * u ^ 6 + 829 / 1270080 * u ^ 7 -
        1 / 9072 * u ^ 8 + 1 / 11664 * u ^ 9) * u by ring]
  refine mul_le_mul_of_nonneg_right ?_ hu_nn
  have h3 := pow_le_pow_left₀ hu_nn hu_hi 3; have h5 := pow_le_pow_left₀ hu_nn hu_hi 5
  have h7 := pow_le_pow_left₀ hu_nn hu_hi 7; have h9 := pow_le_pow_left₀ hu_nn hu_hi 9
  linarith [sq_nonneg (u - 5 / 6), pow_nonneg hu_nn 4, pow_nonneg hu_nn 6, pow_nonneg hu_nn 8]
private lemma gaussianPDFReal_zero_one_mul_exp (t : ℝ) :
    gaussianPDFReal 0 1 t = gaussianPDFReal 0 1 0 * exp (-(t ^ 2 / 2)) := by
  rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
  simp
private lemma green_deriv_kernel_case1 {x : ℝ} (hx : 0 ≤ x) (hx0 : x ≤ 4 / 3) :
    (gaussianPDFReal 0 1 x + x * cdf (gaussianReal 0 1) x) *
      (gaussianPDFReal 0 1 x - x * (1 - cdf (gaussianReal 0 1) x)) ≤
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 x := by
  set φ := gaussianPDFReal 0 1; set Φ : ℝ → ℝ := fun w ↦ cdf (gaussianReal 0 1) w
  have hφ0_pos : 0 < φ 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hφ_eq : ∀ t, φ t = φ 0 * exp (-(t ^ 2 / 2)) := gaussianPDFReal_zero_one_mul_exp
  set u : ℝ := x ^ 2 / 2; have hu_nn : 0 ≤ u := by positivity
  have hu_hi : u ≤ 8 / 9 := by dsimp only [u]; nlinarith
  let P : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 40 - t ^ 7 / 336 + t ^ 9 / 3456
  have hΦ_sub : Φ x - 1 / 2 ≤ φ 0 * P x := sub_nonneg.mp <|
    nonneg_of_deriv_nonneg_Ici (fun t ↦ φ 0 * P t - (Φ t - 1 / 2))
      (fun t ↦ φ 0 * (1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 +
        (t ^ 2 / 2) ^ 4 / 24) - φ t)
      (by dsimp only [P, Φ]; rw [TauCeti.Probability.cdf_gaussianReal_zero_one 0]; norm_num)
      (fun t ↦ by
        have hp : HasDerivAt P (1 - t ^ 2 / 2 + (t ^ 2 / 2) ^ 2 / 2 - (t ^ 2 / 2) ^ 3 / 6 +
            (t ^ 2 / 2) ^ 4 / 24) t := by
          dsimp only [P]
          convert ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 40)).sub ((hasDerivAt_pow 7 t).div_const 336)).add
            ((hasDerivAt_pow 9 t).div_const 3456) using 1; ring
        exact (hp.const_mul (φ 0)).sub
          ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).sub_const (1 / 2)))
      (fun t _ ↦ by
        rw [hφ_eq t]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (exp_neg_taylor_bounds (by positivity : 0 ≤ t ^ 2 / 2)).2 hφ0_pos.le)) hx
  have hΦ_ge : 0 ≤ Φ x - 1 / 2 := nonneg_of_deriv_nonneg_Ici (fun t ↦ Φ t - 1 / 2) φ
    (by dsimp only [Φ]; rw [TauCeti.Probability.cdf_gaussianReal_zero_one 0]; norm_num)
    (fun t ↦ (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).sub_const (1 / 2))
    (fun t _ ↦ gaussianPDFReal_nonneg 0 1 t) hx
  obtain ⟨hE_lo, hE_hi⟩ := exp_neg_taylor_bounds hu_nn
  let E_hi := 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24; let E_lo := 1 - u + u ^ 2 / 2 - u ^ 3 / 6
  have hsq_le : (φ x + x * (Φ x - 1 / 2)) ^ 2 ≤ (φ 0) ^ 2 * (E_hi + x * P x) ^ 2 := by
    have ha : φ x ≤ φ 0 * E_hi := by rw [hφ_eq x]; exact mul_le_mul_of_nonneg_left hE_hi hφ0_pos.le
    have h2 : φ x + x * (Φ x - 1 / 2) ≤ φ 0 * (E_hi + x * P x) := by
      linarith [mul_le_mul_of_nonneg_left hΦ_sub hx]
    exact (pow_le_pow_left₀ (add_nonneg (gaussianPDFReal_nonneg 0 1 x) (mul_nonneg hx hΦ_ge))
      h2 2).trans_eq (by ring)
  have hpoly : (E_hi + x * P x) ^ 2 - E_lo ≤ 3.1415 * u := by
    rw [show x * P x = 2 * u * (1 - u / 3 + u ^ 2 / 10 - u ^ 3 / 42 + u ^ 4 / 216) by
      dsimp only [P, u]; ring]; exact poly_bound_case1 hu_nn hu_hi
  have hφ0_sq : (φ 0) ^ 2 = (2 * π)⁻¹ := by
    change (gaussianPDFReal 0 1 0) ^ 2 = (2 * π)⁻¹
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one, inv_pow,
      sq_sqrt (by positivity : 0 ≤ 2 * π)]
  have hmain : (φ 0) ^ 2 * (E_hi + x * P x) ^ 2 - (φ 0) ^ 2 * E_lo ≤ u / 2 := by
    calc (φ 0) ^ 2 * (E_hi + x * P x) ^ 2 - (φ 0) ^ 2 * E_lo
        = (φ 0) ^ 2 * ((E_hi + x * P x) ^ 2 - E_lo) := by ring
      _ ≤ (φ 0) ^ 2 * (3.1415 * u) := mul_le_mul_of_nonneg_left hpoly (sq_nonneg _)
      _ ≤ (2 * π)⁻¹ * (π * u) := by
          rw [hφ0_sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pi_gt_d4.le hu_nn)
            (by positivity)
      _ = u / 2 := by field_simp [pi_pos.ne']
  have hid : (φ x + x * Φ x) * (φ x - x * (1 - Φ x)) =
      (φ x + x * (Φ x - 1 / 2)) ^ 2 - u / 2 := by dsimp only [u]; ring
  have hrhs : φ 0 * φ x = (φ 0) ^ 2 * exp (-u) := by rw [hφ_eq x]; dsimp only [u]; ring
  have hlo2 : (φ 0) ^ 2 * E_lo ≤ (φ 0) ^ 2 * exp (-u) :=
    mul_le_mul_of_nonneg_left hE_lo (sq_nonneg _)
  change (φ x + x * Φ x) * (φ x - x * (1 - Φ x)) ≤ φ 0 * φ x
  linarith
private lemma green_deriv_kernel_case2 {x : ℝ} (hx0 : 4 / 3 ≤ x) :
    (gaussianPDFReal 0 1 x + x * cdf (gaussianReal 0 1) x) *
      (gaussianPDFReal 0 1 x - x * (1 - cdf (gaussianReal 0 1) x)) ≤
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 x := by
  have hx : 0 ≤ x := by linarith
  set φ := gaussianPDFReal 0 1; set Φ : ℝ → ℝ := fun w ↦ cdf (gaussianReal 0 1) w
  have hφ0_pos : 0 < φ 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hφ_eq : ∀ t, φ t = φ 0 * exp (-(t ^ 2 / 2)) := gaussianPDFReal_zero_one_mul_exp
  let K3 : ℝ → ℝ := fun t ↦ (t ^ 2 + 2) * φ t - (t ^ 3 + 3 * t) * (1 - Φ t)
  have hK3_nn : ∀ t, 0 ≤ K3 t := antitone_nonneg_of_tendsto_zero (f := K3)
    (f' := fun t ↦ -3 * ((1 + t ^ 2) * (1 - Φ t) - t * φ t))
    (fun t ↦ by
      have hp : HasDerivAt φ (-t * φ t) t := by
        simpa only [sub_zero, NNReal.coe_one, div_one] using
          TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
      have hq : HasDerivAt (fun s ↦ 1 - Φ s) (-φ t) t :=
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub 1
      have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 2) (2 * t) t :=
        ((hasDerivAt_pow 2 t).add_const (2 : ℝ)).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 + 3 * s) (3 * t ^ 2 + 3) t :=
        ((hasDerivAt_pow 3 t).add ((hasDerivAt_id' t).const_mul (3 : ℝ))).congr_deriv (by ring)
      exact ((hp1.mul hp).sub (hp2.mul hq)).congr_deriv (by ring))
    (fun t ↦ by linarith [green_coeff_right_nonneg t])
    (by
      have h1 : Tendsto (fun t ↦ (t ^ 2 * φ t + 2 * (t ^ 0 * φ t)) -
          (t ^ 3 * (1 - Φ t) + 3 * (t ^ 1 * (1 - Φ t)))) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_mul_gaussianPDFReal_atTop 2).add
          ((tendsto_pow_mul_gaussianPDFReal_atTop 0).const_mul 2)).sub
          ((tendsto_pow_mul_one_sub_cdf_atTop 3).add
            ((tendsto_pow_mul_one_sub_cdf_atTop 1).const_mul 3))
      exact h1.congr fun _ ↦ by dsimp only [K3]; ring)
  let K4 : ℝ → ℝ := fun t ↦ (t ^ 4 + 6 * t ^ 2 + 3) * (1 - Φ t) - (t ^ 3 + 5 * t) * φ t
  have hK4_x : 0 ≤ K4 x := antitone_nonneg_of_tendsto_zero (f := K4) (f' := fun t ↦ -4 * K3 t)
    (fun t ↦ by
      have hp : HasDerivAt φ (-t * φ t) t := by
        simpa only [sub_zero, NNReal.coe_one, div_one] using
          TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 t
      have hq : HasDerivAt (fun s ↦ 1 - Φ s) (-φ t) t :=
        (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).const_sub 1
      have hp1 : HasDerivAt (fun s : ℝ ↦ s ^ 4 + 6 * s ^ 2 + 3) (4 * t ^ 3 + 12 * t) t :=
        (((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul (6 : ℝ))).add_const
          (3 : ℝ)).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 + 5 * s) (3 * t ^ 2 + 5) t :=
        ((hasDerivAt_pow 3 t).add ((hasDerivAt_id' t).const_mul (5 : ℝ))).congr_deriv (by ring)
      exact ((hp1.mul hq).sub (hp2.mul hp)).congr_deriv (by dsimp only [K3]; ring))
    (fun t ↦ by linarith [hK3_nn t])
    (by
      have h1 : Tendsto (fun t ↦ (t ^ 4 * (1 - Φ t) + 6 * (t ^ 2 * (1 - Φ t)) +
          3 * (t ^ 0 * (1 - Φ t))) - (t ^ 3 * φ t + 5 * (t ^ 1 * φ t))) atTop (𝓝 0) := by
        simpa using (((tendsto_pow_mul_one_sub_cdf_atTop 4).add
          ((tendsto_pow_mul_one_sub_cdf_atTop 2).const_mul 6)).add
          ((tendsto_pow_mul_one_sub_cdf_atTop 0).const_mul 3)).sub
          ((tendsto_pow_mul_gaussianPDFReal_atTop 3).add
            ((tendsto_pow_mul_gaussianPDFReal_atTop 1).const_mul 5))
      exact h1.congr fun _ ↦ by dsimp only [K4]; ring) x
  let D : ℝ := x ^ 4 + 6 * x ^ 2 + 3; have hD_pos : 0 < D := by positivity
  let q4 : ℝ := (x ^ 3 + 5 * x) * φ x / D
  have hq_ge : q4 ≤ 1 - Φ x := by
    dsimp only [q4, D]; rw [div_le_iff₀ hD_pos]; dsimp only [K4] at hK4_x; linarith
  have hf1 : φ x - x * (1 - Φ x) ≤ φ x * (x ^ 2 + 3) / D := by
    have h2 : φ x - x * q4 = φ x * (x ^ 2 + 3) / D := by
      dsimp only [q4, D]; field_simp [hD_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hq_ge hx]
  have hφ_pos : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero
  refine ((mul_le_mul (by linarith : φ x + x * Φ x ≤ φ x * (x ^ 2 + 3) / D + x) hf1
    (sub_nonneg.mpr (mul_one_sub_cdf_le_gaussianPDFReal x)) (by positivity)).trans_eq
    (by ring : (φ x * (x ^ 2 + 3) / D + x) * (φ x * (x ^ 2 + 3) / D) =
      (φ x * (x ^ 2 + 3) / D + x) * (x ^ 2 + 3) / D * φ x)).trans
    (mul_le_mul_of_nonneg_right ?_ hφ_pos.le)
  have hφ_hi : φ x ≤ φ 0 * 2 / (2 + x ^ 2) := by
    rw [hφ_eq x, mul_div_assoc]; refine mul_le_mul_of_nonneg_left ?_ hφ0_pos.le
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith [add_one_le_exp (x ^ 2 / 2)]
  have hφ0_lo : (19 : ℝ) / 48 ≤ φ 0 := by
    change (19 : ℝ) / 48 ≤ gaussianPDFReal 0 1 0
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one]
    rw [le_inv_comm₀ (by positivity) (sqrt_pos.mpr (by positivity)),
      show ((19 : ℝ) / 48)⁻¹ = 48 / 19 by norm_num]
    exact sqrt_le_iff.mpr ⟨by positivity, by linarith [pi_lt_d4]⟩
  let y : ℝ := x - 4 / 3; have hy : 0 ≤ y := by dsimp only [y]; linarith
  have hx_eq : x = 4 / 3 + y := by dsimp only [y]; ring
  have hM_pos : 0 < 2 + x ^ 2 := by positivity
  refine (by gcongr : (φ x * (x ^ 2 + 3) / D + x) * (x ^ 2 + 3) / D ≤
    (φ 0 * 2 / (2 + x ^ 2) * (x ^ 2 + 3) / D + x) * (x ^ 2 + 3) / D).trans
    ((div_le_iff₀ hD_pos).mpr ?_)
  have hd_nn : 0 ≤ D ^ 2 * (2 + x ^ 2) - 2 * (x ^ 2 + 3) ^ 2 := by
    dsimp only [D]; rw [hx_eq]; ring_nf; positivity
  have hclears : 0 ≤ φ 0 * (D ^ 2 * (2 + x ^ 2) - 2 * (x ^ 2 + 3) ^ 2) -
      x * (x ^ 2 + 3) * D * (2 + x ^ 2) := by
    have h19 : 0 ≤ (19 : ℝ) / 48 * (D ^ 2 * (2 + x ^ 2) - 2 * (x ^ 2 + 3) ^ 2) -
        x * (x ^ 2 + 3) * D * (2 + x ^ 2) := by dsimp only [D]; rw [hx_eq]; ring_nf; positivity
    linarith [mul_le_mul_of_nonneg_right hφ0_lo hd_nn]
  have hident : φ 0 * D - (φ 0 * 2 / (2 + x ^ 2) * (x ^ 2 + 3) / D + x) * (x ^ 2 + 3) =
      (φ 0 * (D ^ 2 * (2 + x ^ 2) - 2 * (x ^ 2 + 3) ^ 2) -
        x * (x ^ 2 + 3) * D * (2 + x ^ 2)) / (D * (2 + x ^ 2)) := by
    field_simp [hD_pos.ne', hM_pos.ne']; ring
  linarith [div_nonneg hclears (mul_pos hD_pos hM_pos).le]
private lemma green_deriv_kernel_le (x : ℝ) :
    (gaussianPDFReal 0 1 x + x * cdf (gaussianReal 0 1) x) *
      (gaussianPDFReal 0 1 x - x * (1 - cdf (gaussianReal 0 1) x)) ≤
      gaussianPDFReal 0 1 0 * gaussianPDFReal 0 1 x := by
  wlog hx : 0 ≤ x generalizing x
  · push Not at hx; have h := this (-x) (neg_nonneg.mpr hx.le)
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.gaussianPDFReal_zero_neg] at h; linarith
  exact (le_or_gt x (4 / 3)).elim (green_deriv_kernel_case1 hx)
    fun hx0 ↦ green_deriv_kernel_case2 hx0.le
private lemma normalSteinSol_bounded_of_lipschitzWith {g : ℝ → ℝ} {L : ℝ≥0}
    (hg_lip : LipschitzWith L g) : ∃ B, ∀ y, |normalSteinSol g y| ≤ B := by
  have hg_int := integrable_gaussianReal_of_lipschitzWith hg_lip 0 1
  set m_g : ℝ := ∫ z, g z ∂gaussianReal 0 1
  have hlin : ∀ u, |g u - m_g| ≤ |g 0 - m_g| + (L : ℝ) * |u| := fun u ↦ by
    have hlip := hg_lip.dist_le_mul u 0; rw [Real.dist_eq, Real.dist_eq, sub_zero] at hlip
    linarith [abs_sub_le (g u) (g 0) m_g]
  have hi : Integrable (fun u ↦ (g u - m_g) * exp (-(u ^ 2 / 2))) :=
    integrable_gaussianReal_iff_exp_neg_half_sq.mp (hg_int.sub (integrable_const m_g))
  have hu_int := integrable_gaussianReal_iff_exp_neg_half_sq.mp
    (TauCeti.Probability.integrable_abs_gaussianReal 0 1)
  have hu_abs : Integrable (fun u ↦ |u| * exp (-(u ^ 2 / 2))) := hu_int
  have htail_s : ∀ s : Set ℝ, MeasurableSet s →
      |∫ u in s, (g u - m_g) * exp (-(u ^ 2 / 2))| ≤
        |g 0 - m_g| * (∫ u in s, exp (-(u ^ 2 / 2))) +
          (L : ℝ) * ∫ u in s, |u| * exp (-(u ^ 2 / 2)) := fun s hs ↦
    (abs_setIntegral_le_of_le (g := fun u ↦ |g 0 - m_g| * exp (-(u ^ 2 / 2)) +
        (L : ℝ) * (|u| * exp (-(u ^ 2 / 2)))) hs hi.integrableOn
      (((integrable_exp_neg_half_sq.const_mul _).add (hu_abs.const_mul _)).integrableOn)
      fun u _ ↦ by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        linarith [mul_le_mul_of_nonneg_right (hlin u) (exp_pos (-(u ^ 2 / 2))).le]).trans_eq
      (by rw [integral_add (integrable_exp_neg_half_sq.const_mul _).integrableOn
        (hu_abs.const_mul _).integrableOn, integral_const_mul, integral_const_mul])
  refine ⟨sqrt (π / 2) * |g 0 - m_g| + L, fun y ↦ ?_⟩
  have hexp_cancel : exp (y ^ 2 / 2) * exp (-(y ^ 2 / 2)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  rcases le_or_gt y 0 with hy | hy
  · rw [normalSteinSol_apply, abs_mul, abs_of_pos (exp_pos _)]
    have h1 := htail_s (Iic y) measurableSet_Iic
    have hc1 : (∫ u in Iic y, |u| * exp (-(u ^ 2 / 2))) = exp (-(y ^ 2 / 2)) := by
      rw [setIntegral_congr_fun measurableSet_Iic fun u (hu : u ≤ y) ↦ show
        |u| * exp (-(u ^ 2 / 2)) = -(u * exp (-(u ^ 2 / 2))) by
          rw [abs_of_nonpos (hu.trans hy), neg_mul],
        integral_neg, (setIntegral_mul_exp_neg_half_sq y).1, neg_neg]
    rw [hc1] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (y ^ 2 / 2)).le,
      mul_le_mul_of_nonneg_right (exp_mul_setIntegral_Iic_exp_neg_half_sq_le_sqrt_pi_div_two hy)
        (abs_nonneg (g 0 - m_g)),
      show (L : ℝ) * (exp (y ^ 2 / 2) * exp (-(y ^ 2 / 2))) = L by rw [hexp_cancel, mul_one]]
  · rw [normalSteinSol_eq_neg_exp_mul_setIntegral_Ioi hg_int, abs_mul, abs_neg,
      abs_of_pos (exp_pos _)]
    have h1 := htail_s (Ioi y) measurableSet_Ioi
    have hc2 : (∫ u in Ioi y, |u| * exp (-(u ^ 2 / 2))) = exp (-(y ^ 2 / 2)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun u (hu : y < u) ↦ by
        rw [abs_of_pos (hy.trans hu)], (setIntegral_mul_exp_neg_half_sq y).2]
    rw [hc2] at h1
    linarith [mul_le_mul_of_nonneg_left h1 (exp_pos (y ^ 2 / 2)).le,
      mul_le_mul_of_nonneg_right (exp_mul_setIntegral_Ioi_exp_neg_half_sq_le_sqrt_pi_div_two hy.le)
        (abs_nonneg (g 0 - m_g)),
      show (L : ℝ) * (exp (y ^ 2 / 2) * exp (-(y ^ 2 / 2))) = L by rw [hexp_cancel, mul_one]]
private lemma contDiff_one_green_bounds {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {L : ℝ≥0}
    (hg_lip : LipschitzWith L g) (hL : ∀ w, |deriv g w| ≤ L) (x : ℝ) :
    |normalSteinSol g x| ≤ L ∧ |deriv (normalSteinSol g) x| ≤ sqrt (2 / π) * L ∧
      |deriv (deriv (normalSteinSol g)) x| ≤ 2 * L := by
  set φ := gaussianPDFReal 0 1; set Φ : ℝ → ℝ := fun w ↦ cdf (gaussianReal 0 1) w
  let γ := gaussianReal 0 1; have hc_dg : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hc_Φ : Continuous Φ := Differentiable.continuous fun w ↦
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero w).differentiableAt
  have hΦ_nn : ∀ w, 0 ≤ Φ w := fun w ↦ (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w).le
  have h1Φ_nn : ∀ w, 0 ≤ 1 - Φ w := fun w ↦
    sub_nonneg.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero w).le
  have hint_l : ∀ y, IntegrableOn (fun w ↦ deriv g w * Φ w) (Iic y) := fun y ↦
    ((integrableOn_cdf_gaussianReal_Iic y).const_mul (L : ℝ)).mono'
      (hc_dg.mul hc_Φ).aestronglyMeasurable ((ae_restrict_mem measurableSet_Iic).mono fun w _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΦ_nn w)]
        exact mul_le_mul_of_nonneg_right (hL w) (hΦ_nn w))
  have hint_r : ∀ y, IntegrableOn (fun w ↦ deriv g w * (1 - Φ w)) (Ioi y) := fun y ↦
    ((integrableOn_one_sub_cdf_gaussianReal_Ioi y).const_mul (L : ℝ)).mono'
      (hc_dg.mul (continuous_const.sub hc_Φ)).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun w _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h1Φ_nn w)]
        exact mul_le_mul_of_nonneg_right (hL w) (h1Φ_nn w))
  let I_l := fun y ↦ ∫ w in Iic y, deriv g w * Φ w
  let I_r := fun y ↦ ∫ w in Ioi y, deriv g w * (1 - Φ w)
  have hIl_hd : ∀ y, HasDerivAt I_l (deriv g y * Φ y) y := fun y ↦
    hasDerivAt_setIntegral_Iic_of_integrableOn (hint_l (y + 1)) (hc_dg.mul hc_Φ).continuousAt
  have hIr_hd : ∀ y, HasDerivAt I_r (-(deriv g y * (1 - Φ y))) y := fun y ↦
    (hint_r (y - 1)).hasDerivAt_integral_Ioi
      ((hc_dg.mul (continuous_const.sub hc_Φ)).continuousAt) (sub_one_lt y)
  set c₀ : ℝ := (I_l 0 - I_r 0) - g 0
  have hdiff_const : ∀ y, (I_l y - I_r y) - g y = c₀ := fun y ↦ by
    have hd0 : ∀ s, HasDerivAt (fun t ↦ (I_l t - I_r t) - g t) 0 s := fun s ↦ by
      convert ((hIl_hd s).sub (hIr_hd s)).sub (hg.differentiable_one s).hasDerivAt using 1; ring
    exact is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt) (fun s ↦ (hd0 s).deriv) y 0
  let w_g : ℝ → ℝ := fun y ↦ -((1 - Φ y) / φ y) * I_l y - (Φ y / φ y) * I_r y
  have hw_hd : ∀ y, HasDerivAt w_g (y * w_g y + (I_l y - I_r y)) y := fun y ↦ by
    have hφ_pos : 0 < φ y := gaussianPDFReal_pos 0 1 y one_ne_zero
    have hd_φ : HasDerivAt φ (-y * φ y) y := by
      simpa only [sub_zero, NNReal.coe_one, div_one] using
        TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 y
    have hd_Φ : HasDerivAt Φ (φ y) y :=
      TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero y
    let H : ℝ → ℝ := fun s ↦ (Φ s - 1) * I_l s - Φ s * I_r s
    have hd_invφ : HasDerivAt (fun s ↦ (φ s)⁻¹) (y * (φ y)⁻¹) y :=
      (hd_φ.inv hφ_pos.ne').congr_deriv (by field_simp [hφ_pos.ne'])
    have hd_H : HasDerivAt H (φ y * (I_l y - I_r y)) y :=
      (((hd_Φ.sub_const 1).mul (hIl_hd y)).sub (hd_Φ.mul (hIr_hd y))).congr_deriv (by ring)
    rw [show w_g = fun s ↦ (φ s)⁻¹ * H s from funext fun s ↦ by dsimp only [w_g, H]; ring]
    exact (hd_invφ.mul hd_H).congr_deriv (by field_simp [hφ_pos.ne'])
  have hIl_bound : ∀ y, |I_l y| ≤ (L : ℝ) * (y * Φ y + φ y) := fun y ↦
    (abs_setIntegral_le_of_le measurableSet_Iic (hint_l y)
      ((integrableOn_cdf_gaussianReal_Iic y).const_mul _) fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (hΦ_nn w)]
        exact mul_le_mul_of_nonneg_right (hL w) (hΦ_nn w)).trans_eq
      (by rw [integral_const_mul, setIntegral_Iic_cdf_gaussianReal])
  have hIr_bound : ∀ y, |I_r y| ≤ (L : ℝ) * (φ y - y * (1 - Φ y)) := fun y ↦
    (abs_setIntegral_le_of_le measurableSet_Ioi (hint_r y)
      ((integrableOn_one_sub_cdf_gaussianReal_Ioi y).const_mul _) fun w _ ↦ by
        rw [abs_mul, abs_of_nonneg (h1Φ_nn w)]
        exact mul_le_mul_of_nonneg_right (hL w) (h1Φ_nn w)).trans_eq
      (by rw [integral_const_mul, setIntegral_Ioi_one_sub_cdf_gaussianReal])
  have hw_bdd : ∀ y, |w_g y| ≤ L := fun y ↦ by
    have hφ_pos : 0 < φ y := gaussianPDFReal_pos 0 1 y one_ne_zero
    dsimp only [w_g]; rw [show -((1 - Φ y) / φ y) * I_l y - Φ y / φ y * I_r y =
      -((1 - Φ y) / φ y * I_l y + Φ y / φ y * I_r y) by ring, abs_neg]
    refine ((abs_add_le _ _).trans ?_).trans_eq
      (show ((1 - Φ y) / φ y) * ((L : ℝ) * (y * Φ y + φ y)) +
        (Φ y / φ y) * ((L : ℝ) * (φ y - y * (1 - Φ y))) = L by field_simp [hφ_pos.ne']; ring)
    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (h1Φ_nn y) hφ_pos.le),
      abs_of_nonneg (div_nonneg (hΦ_nn y) hφ_pos.le)]
    exact add_le_add (mul_le_mul_of_nonneg_left (hIl_bound y) (div_nonneg (h1Φ_nn y) hφ_pos.le))
      (mul_le_mul_of_nonneg_left (hIr_bound y) (div_nonneg (hΦ_nn y) hφ_pos.le))
  have hg_int : Integrable g γ := integrable_gaussianReal_of_lipschitzWith hg_lip 0 1
  have hxw_int : Integrable (fun y ↦ y * w_g y) γ :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul (L : ℝ)).mono'
      (continuous_id.mul (Differentiable.continuous fun y ↦
        (hw_hd y).differentiableAt)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm |y|]
        exact mul_le_mul_of_nonneg_right (hw_bdd y) (abs_nonneg y))
  have hdw_eq : deriv w_g = fun y ↦ y * w_g y + (g y + c₀) := funext fun y ↦ by
    rw [(hw_hd y).deriv]; linarith [hdiff_const y]
  have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal w_g
    (fun y ↦ (hw_hd y).differentiableAt) hxw_int
    (hdw_eq ▸ hxw_int.add (hg_int.add (integrable_const c₀)))
  have hc₀_eq : c₀ = -∫ z, g z ∂γ := by
    have hadd1 : Integrable (fun y ↦ g y + c₀) γ := hg_int.add (integrable_const c₀)
    have hrhs : (∫ y, deriv w_g y ∂γ) = (∫ y, y * w_g y ∂γ) + ((∫ y, g y ∂γ) + c₀) := by
      rw [hdw_eq]; change (∫ y, (fun y ↦ y * w_g y) y + (fun y ↦ g y + c₀) y ∂γ) = _
      rw [integral_add hxw_int hadd1]; congr 1; change (∫ y, g y + (fun _ ↦ c₀) y ∂γ) = _
      rw [integral_add hg_int (integrable_const c₀), integral_const]; simp [γ]
    dsimp only [γ] at hibp hrhs ⊢; linarith
  have hw_eq_sol : w_g = normalSteinSol g := eq_of_normalSteinOp_eq_of_bounded
    (fun y ↦ (hw_hd y).differentiableAt) (differentiable_normalSteinSol hg.continuous hg_int)
    ⟨L, hw_bdd⟩ (normalSteinSol_bounded_of_lipschitzWith hg_lip) fun y ↦ by
      rw [normalSteinOp_apply, (hw_hd y).deriv, normalSteinOp_normalSteinSol hg.continuous hg_int]
      linarith [hdiff_const y, hc₀_eq]
  have hφ_pos : 0 < φ x := gaussianPDFReal_pos 0 1 x one_ne_zero
  refine ⟨hw_eq_sol ▸ hw_bdd x, ?_, ?_⟩
  · rw [← hw_eq_sol, (hw_hd x).deriv]
    set a_l : ℝ := (φ x - x * (1 - Φ x)) / φ x; set a_r : ℝ := (φ x + x * Φ x) / φ x
    have hal_nn : 0 ≤ a_l :=
      div_nonneg (sub_nonneg.mpr (mul_one_sub_cdf_le_gaussianPDFReal x)) hφ_pos.le
    have har_nn : 0 ≤ a_r := div_nonneg (by
      have h := mul_one_sub_cdf_le_gaussianPDFReal (-x)
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        TauCeti.Probability.gaussianPDFReal_zero_neg] at h; dsimp only [Φ, φ]; linarith) hφ_pos.le
    rw [show x * w_g x + (I_l x - I_r x) = a_l * I_l x - a_r * I_r x by
      dsimp only [w_g, a_l, a_r]; field_simp [hφ_pos.ne']; ring]
    have h2φ0 : 2 * φ 0 = sqrt (2 / π) := by
      change 2 * gaussianPDFReal 0 1 0 = sqrt (2 / π)
      rw [TauCeti.Probability.gaussianPDFReal_zero_one, sqrt_div zero_le_two, sqrt_mul zero_le_two]
      simp only [zero_pow two_ne_zero, zero_div, neg_zero, exp_zero, mul_one]
      field_simp [(sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne']
      exact (sq_sqrt zero_le_two).symm
    calc |a_l * I_l x - a_r * I_r x|
        ≤ a_l * ((L : ℝ) * (x * Φ x + φ x)) + a_r * ((L : ℝ) * (φ x - x * (1 - Φ x))) := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hal_nn, abs_of_nonneg har_nn]
          exact add_le_add (mul_le_mul_of_nonneg_left (hIl_bound x) hal_nn)
            (mul_le_mul_of_nonneg_left (hIr_bound x) har_nn)
      _ = 2 * (((φ x + x * Φ x) * (φ x - x * (1 - Φ x))) / φ x) * L := by
          dsimp only [a_l, a_r]; field_simp [hφ_pos.ne']; ring
      _ ≤ sqrt (2 / π) * L := h2φ0 ▸ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hφ_pos).mpr (green_deriv_kernel_le x)) zero_le_two) L.coe_nonneg
  · have hd2_sol : HasDerivAt (deriv (normalSteinSol g))
        ((1 * w_g x + x * (x * w_g x + (I_l x - I_r x))) + deriv g x) x := by
      rw [show deriv (normalSteinSol g) = fun y ↦ y * w_g y + (g y - ∫ z, g z ∂γ) by
        rw [← hw_eq_sol, hdw_eq, hc₀_eq]; funext y; ring]
      exact ((hasDerivAt_id' x).mul (hw_hd x)).add
        ((hg.differentiable_one x).hasDerivAt.sub_const _)
    rw [hd2_sol.deriv]
    set c_l := ((1 + x ^ 2) * (1 - Φ x) - x * φ x) / φ x
    set c_r := ((1 + x ^ 2) * Φ x + x * φ x) / φ x
    have hcl_nn : 0 ≤ c_l := div_nonneg (green_coeff_right_nonneg x) hφ_pos.le
    have hcr_nn : 0 ≤ c_r := div_nonneg (by
      have h := green_coeff_right_nonneg (-x)
      rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
        TauCeti.Probability.gaussianPDFReal_zero_neg] at h; dsimp only [Φ, φ]; linarith) hφ_pos.le
    rw [show (1 * w_g x + x * (x * w_g x + (I_l x - I_r x))) + deriv g x =
      deriv g x - (c_l * I_l x + c_r * I_r x) by
        dsimp only [w_g, c_l, c_r]; field_simp [hφ_pos.ne']; ring]
    calc |deriv g x - (c_l * I_l x + c_r * I_r x)|
        ≤ L + (c_l * ((L : ℝ) * (x * Φ x + φ x)) + c_r * ((L : ℝ) * (φ x - x * (1 - Φ x)))) := by
          refine (abs_sub _ _).trans (add_le_add (hL x) ((abs_add_le _ _).trans ?_))
          rw [abs_mul, abs_mul, abs_of_nonneg hcl_nn, abs_of_nonneg hcr_nn]
          exact add_le_add (mul_le_mul_of_nonneg_left (hIl_bound x) hcl_nn)
            (mul_le_mul_of_nonneg_left (hIr_bound x) hcr_nn)
      _ = 2 * L := by dsimp only [c_l, c_r]; field_simp [hφ_pos.ne']; ring
private lemma exists_smooth_approx_stein {h : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L h)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ (∀ w, |deriv g w| ≤ L) ∧
      ∀ z, normalSteinSol h z = normalSteinSol (fun u ↦ h u - g u) z + normalSteinSol g z ∧
        |normalSteinSol (fun u ↦ h u - g u) z| ≤ δ ∧
        deriv (normalSteinSol h) z =
          deriv (normalSteinSol (fun u ↦ h u - g u)) z + deriv (normalSteinSol g) z ∧
        |deriv (normalSteinSol (fun u ↦ h u - g u)) z| ≤ δ := by
  obtain ⟨g, hg_smooth, hg_lip, hg_dist⟩ :=
    hL.exists_contDiff_lipschitzWith_dist_lt (div_pos hδ (by norm_num : (0 : ℝ) < 8))
  have hg_c1 : ContDiff ℝ 1 g := hg_smooth.of_le (by simp)
  have hg_d1 : ∀ w, |deriv g w| ≤ L := fun w ↦ by
    simpa [Real.norm_eq_abs] using norm_deriv_le_of_lipschitz (𝕜 := ℝ) hg_lip (x₀ := w)
  have hh_int := integrable_gaussianReal_of_lipschitzWith hL 0 1
  have hg_int := integrable_gaussianReal_of_lipschitzWith hg_lip 0 1
  have hdiff_cont : Continuous (fun u ↦ h u - g u) := hL.continuous.sub hg_c1.continuous
  have hpt : ∀ z, |h z - g z| ≤ δ / 8 := fun z ↦ by
    have hd := (hg_dist z).le; rwa [Real.dist_eq, abs_sub_comm] at hd
  have hsol_eq : ∀ w, normalSteinSol h w =
      normalSteinSol (fun u ↦ h u - g u) w + normalSteinSol g w := fun w ↦ by
    rw [normalSteinSol_sub hh_int hg_int, sub_add_cancel]
  have hsqrt_le : sqrt (π / 2) ≤ 2 := sqrt_le_iff.mpr ⟨zero_le_two, by linarith [pi_lt_d4]⟩
  refine ⟨g, hg_c1, hg_lip, hg_d1, fun z ↦ ⟨hsol_eq z, ?_, ?_, ?_⟩⟩
  · linarith [abs_normalSteinSol_le_of_abs_le hdiff_cont hpt z,
      mul_le_mul_of_nonneg_right hsqrt_le (by positivity : 0 ≤ δ / 4)]
  · rw [funext hsol_eq, ← Pi.add_def,
      deriv_add (differentiable_normalSteinSol hdiff_cont (hh_int.sub hg_int) z)
        (differentiable_normalSteinSol hg_c1.continuous hg_int z)]
  · linarith [abs_deriv_normalSteinSol_le_of_abs_le hdiff_cont hpt z]

/-- Sharp magic-factor derivative bound `|deriv (normalSteinSol h) x| ≤ √(2 / π) * L`. -/
theorem abs_deriv_normalSteinSol_le_sqrt_two_div_pi_of_lipschitzWith {h : ℝ → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L h) (x : ℝ) : |deriv (normalSteinSol h) x| ≤ sqrt (2 / π) * L := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨g, hg_c1, hg_lip, hg_d1, hg_err⟩ := exists_smooth_approx_stein hL hδ
  obtain ⟨_, _, hdecomp, herr⟩ := hg_err x; rw [hdecomp]
  linarith [abs_add_le (deriv (normalSteinSol (fun u ↦ h u - g u)) x) (deriv (normalSteinSol g) x),
    (contDiff_one_green_bounds hg_c1 hg_lip hg_d1 x).2.1]
end GreenKernelRegularity
end ProbabilityTheory
