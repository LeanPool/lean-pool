/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Integral bounds under weak convergence

The second moment bound furnished by the cell estimates controls the error of bounded
continuous truncation on both sides of the weak limit in Lemma `arr`.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace FPPFluctuations.Arr

section Portmanteau

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω]

/-- Fatou under weak convergence for a continuous nonnegative functional. -/
theorem lintegral_le_of_tendsto {ν : ℕ → ProbabilityMeasure Ω} {μ : ProbabilityMeasure Ω}
    (hν : Tendsto ν atTop (𝓝 μ)) {f : Ω → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) {C : ℝ≥0∞}
    (h : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (f x) ∂(ν k : Measure Ω) ≤ C) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂(μ : Measure Ω) ≤ C :=
  (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf hf0 (fun _ hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG)).trans
    (liminf_le_of_frequently_le' h.frequently)

end Portmanteau

private theorem arr_abs_sub_clip_le (a : ℝ) {K : ℝ} (hK : 0 < K) :
    |a - max (-K) (min K a)| ≤ a ^ 2 / K := by
  by_cases hhi : K ≤ a
  · rw [min_eq_left hhi, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr hhi),
      le_div_iff₀ hK]
    nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hhi)]
  · rw [min_eq_right (le_of_not_ge hhi)]
    by_cases hlo : a ≤ -K
    · rw [max_eq_left hlo, abs_of_nonpos (sub_nonpos.mpr hlo), le_div_iff₀ hK]
      nlinarith [mul_nonneg hK.le (sub_nonneg.mpr hlo)]
    · rw [max_eq_right (le_of_not_ge hlo), sub_self, abs_zero]
      exact div_nonneg (sq_nonneg _) hK.le

private theorem arr_integral_clip_error {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] (m : ProbabilityMeasure Ω) {f : Ω → ℝ} (hf : Continuous f)
    {K : ℝ} (hK : 0 < K) (clip : Ω →ᵇ ℝ)
    (hclip : ∀ x, clip x = max (-K) (min K (f x))) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hm : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(m : Measure Ω) ≤ C) :
    |(∫ x, f x ∂(m : Measure Ω)) - ∫ x, clip x ∂(m : Measure Ω)| ≤ C.toReal / K := by
  have hsq : Integrable (fun x ↦ f x ^ 2) (m : Measure Ω) :=
    ⟨(hf.pow 2).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ sq_nonneg (f x))).mpr
        (hm.trans_lt (lt_top_iff_ne_top.mpr hC))⟩
  have htail : Integrable (fun x ↦ f x ^ 2 / K) (m : Measure Ω) := hsq.div_const K
  have hbound : ∀ x, ‖f x - clip x‖ ≤ f x ^ 2 / K := fun x ↦ by
    rw [Real.norm_eq_abs, hclip]
    exact arr_abs_sub_clip_le (f x) hK
  have herr : Integrable (fun x ↦ f x - clip x) (m : Measure Ω) :=
    htail.mono' (hf.sub clip.continuous).measurable.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hc : Integrable clip (m : Measure Ω) := clip.integrable (μ := (m : Measure Ω))
  have hfi : Integrable f (m : Measure Ω) := by
    have heq : (fun x ↦ f x - clip x) + (clip : Ω → ℝ) = f := by
      funext x
      exact sub_add_cancel (f x) (clip x)
    exact heq ▸ herr.add hc
  calc
    |(∫ x, f x ∂(m : Measure Ω)) - ∫ x, clip x ∂(m : Measure Ω)| =
        ‖(∫ x, (f x - clip x) ∂(m : Measure Ω))‖ := by
        rw [Real.norm_eq_abs, integral_sub hfi hc]
    _ ≤ ∫ x, f x ^ 2 / K ∂(m : Measure Ω) :=
      norm_integral_le_of_norm_le htail (Eventually.of_forall hbound)
    _ ≤ C.toReal / K := by
      rw [integral_div,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ sq_nonneg (f x))
          hsq.aestronglyMeasurable]
      exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hC hm) hK.le

section Portmanteau

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [HasOuterApproxClosed Ω]

/-- Convergence of integrals of a continuous functional with uniformly bounded second moments
(uniform integrability). Used for (unity), for `E 𝒟_{0,1}(0,0) ≥ 0` and in (pressure). -/
theorem tendsto_integral_of_tendsto_of_sq {ν : ℕ → ProbabilityMeasure Ω}
    {μ : ProbabilityMeasure Ω} (hν : Tendsto ν atTop (𝓝 μ)) {f : Ω → ℝ} (hf : Continuous f)
    {C : ℝ≥0∞} (hC : C ≠ ∞) (h : ∀ᶠ k in atTop, ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν k : Measure Ω) ≤
    C) :
    Tendsto (fun k => ∫ x, f x ∂(ν k : Measure Ω)) atTop (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  have hμ := lintegral_le_of_tendsto hν (hf.pow 2) (fun x ↦ sq_nonneg (f x)) h
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let K := (C.toReal + 1) / (ε / 3)
  have hK : 0 < K := div_pos (by positivity) (by positivity)
  have hKsmall : C.toReal / K ≤ ε / 3 := by
    apply (div_le_iff₀ hK).mpr
    have hε3 : 0 < ε / 3 := by positivity
    dsimp only [K]
    rw [mul_div_cancel₀ _ hε3.ne']
    linarith
  have hlo (a : ℝ) : -K ≤ max (-K) (min K a) := le_max_left _ _
  have hhi (a : ℝ) : max (-K) (min K a) ≤ K :=
    max_le (by linarith) (min_le_left _ _)
  let clip : Ω →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max (-K) (min K (f x)), continuous_const.max (continuous_const.min hf)⟩ (2 * K)
    (fun x y ↦ by
      change dist (max (-K) (min K (f x))) (max (-K) (min K (f y))) ≤ 2 * K
      rw [Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hlo (f x), hhi (f y)], by linarith [hhi (f x), hlo (f y)]⟩)
  have hclip (x : Ω) : clip x = max (-K) (min K (f x)) := rfl
  have hcliplim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) clip
  filter_upwards [h, Metric.tendsto_nhds.mp hcliplim (ε / 3) (by positivity)] with k hk hmid
  have hfirst := (arr_integral_clip_error (ν k) hf hK clip hclip hC hk).trans hKsmall
  have hlast := (arr_integral_clip_error μ hf hK clip hclip hC hμ).trans hKsmall
  rw [← Real.dist_eq] at hfirst hlast
  change dist (∫ x, f x ∂(ν k : Measure Ω)) (∫ x, f x ∂(μ : Measure Ω)) < ε
  calc
    _ ≤ dist (∫ x, f x ∂(ν k : Measure Ω)) (∫ x, clip x ∂(ν k : Measure Ω)) +
        dist (∫ x, clip x ∂(ν k : Measure Ω)) (∫ x, clip x ∂(μ : Measure Ω)) +
        dist (∫ x, f x ∂(μ : Measure Ω)) (∫ x, clip x ∂(μ : Measure Ω)) := by
      rw [dist_comm (∫ x, f x ∂(μ : Measure Ω))]
      exact dist_triangle4 _ _ _ _
    _ < ε := by linarith

end Portmanteau

end FPPFluctuations.Arr
