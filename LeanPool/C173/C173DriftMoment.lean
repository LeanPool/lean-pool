/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The deterministic time-integral moment bound used in the C173 drift remainder. -/

@[expose] public section

open MeasureTheory Set

namespace C173

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mass_pos (ν : Measure A) [IsFiniteMeasure ν] [NeZero ν] : 0 < ν.real univ :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 (NeZero.ne ν)) (measure_ne_top _ _)

/-- Jensen's moment bound for a normed-space-valued integral over a finite nonzero measure. -/
theorem norm_integral_rpow_le {ν : Measure A} [IsFiniteMeasure ν] [NeZero ν]
    {f : A → E} {q : ℝ} (hq : 1 ≤ q) (hf : Integrable f ν)
    (hqp : Integrable (fun a => ‖f a‖ ^ q) ν) :
    ‖∫ a, f a ∂ν‖ ^ q ≤ (ν.real univ ^ q / ν.real univ) * ∫ a, ‖f a‖ ^ q ∂ν := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hm := mass_pos ν
  have hJ : ((ν.real univ)⁻¹ * ∫ a, ‖f a‖ ∂ν) ^ q ≤
      (ν.real univ)⁻¹ * ∫ a, ‖f a‖ ^ q ∂ν := by
    simpa only [average_eq, smul_eq_mul, Function.comp_def] using
      (convexOn_rpow hq).map_average_le (Real.continuous_rpow_const hq0).continuousOn
        isClosed_Ici (Filter.Eventually.of_forall (fun a => norm_nonneg (f a))) hf.norm hqp
  have hn := mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (μ := ν) f)
    (inv_nonneg.mpr hm.le)
  have hnormed := (Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg _))
    hn hq0).trans hJ
  have hscale := mul_le_mul_of_nonneg_left hnormed (Real.rpow_nonneg hm.le q)
  rw [Real.mul_rpow (inv_nonneg.mpr hm.le) (norm_nonneg _), Real.inv_rpow hm.le,
    ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hm q).ne', one_mul] at hscale
  simpa only [div_eq_mul_inv, mul_assoc] using hscale

/-- Integrating a jointly integrable drift against a finite measure preserves its norm moment. -/
theorem integrable_norm_integral_rpow {μ : Measure Ω} [SFinite μ]
    {ν : Measure A} [IsFiniteMeasure ν] [NeZero ν] {f : Ω × A → E}
    {q : ℝ} (hq : 1 ≤ q) (hf : Integrable f (μ.prod ν))
    (hqp : Integrable (fun z => ‖f z‖ ^ q) (μ.prod ν)) :
    Integrable (fun w => ‖∫ a, f (w, a) ∂ν‖ ^ q) μ := by
  let c := ν.real univ ^ q / ν.real univ
  have hbound : Integrable (fun w => c * ∫ a, ‖f (w, a)‖ ^ q ∂ν) μ :=
    hqp.integral_prod_left.const_mul c
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hmeas := ((Real.continuous_rpow_const hq0).comp continuous_norm).comp_aestronglyMeasurable
    hf.integral_prod_left.aestronglyMeasurable
  refine hbound.mono' hmeas ?_
  filter_upwards [hf.prod_right_ae, hqp.prod_right_ae] with w hw hp
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) q)]
  exact norm_integral_rpow_le hq hw hp

/-- Product integrability of a drift and its norm power gives an integrable
norm power for the random drift integral. -/
theorem driftNormMoment_integrable {μ : Measure Ω} [SFinite μ] {a b : ℝ}
    (hab : a < b) {F : Ω × ℝ → E} {q : ℝ} (hq : 1 ≤ q)
    (hF : Integrable F (μ.prod (volume.restrict (Ioc a b))))
    (hFq : Integrable (fun z ↦ ‖F z‖ ^ q) (μ.prod (volume.restrict (Ioc a b)))) :
    Integrable (fun w ↦ ‖∫ s in a..b, F (w, s)‖ ^ q) μ := by
  let ν := volume.restrict (Ioc a b)
  have hm : 0 < ν.real univ := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
    exact sub_pos.mpr hab
  let : NeZero ν := ⟨fun h => by simp [h] at hm⟩
  simpa only [intervalIntegral.integral_of_le hab.le] using
    integrable_norm_integral_rpow hq hF hFq

/-- A uniform moment bound for a product-measurable drift controls its time integral's moment. -/
theorem integral_norm_integral_rpow_le {μ : Measure Ω} [SFinite μ]
    {ν : Measure A} [IsFiniteMeasure ν] [NeZero ν] {f : Ω × A → E}
    {q M : ℝ} (hq : 1 ≤ q) (hf : Integrable f (μ.prod ν))
    (hqp : Integrable (fun z => ‖f z‖ ^ q) (μ.prod ν))
    (hM : ∀ᵐ a ∂ν, (∫ w, ‖f (w, a)‖ ^ q ∂μ) ≤ M) :
    (∫ w, ‖∫ a, f (w, a) ∂ν‖ ^ q ∂μ) ≤ ν.real univ ^ q * M := by
  have hm := mass_pos ν
  let c := ν.real univ ^ q / ν.real univ
  have hc : 0 ≤ c := div_nonneg (Real.rpow_nonneg hm.le _) hm.le
  have hle : (fun w => ‖∫ a, f (w, a) ∂ν‖ ^ q) ≤ᵐ[μ]
      (fun w => c * ∫ a, ‖f (w, a)‖ ^ q ∂ν) := by
    filter_upwards [hf.prod_right_ae, hqp.prod_right_ae] with w hw hp
    exact norm_integral_rpow_le hq hw hp
  have hbound : Integrable (fun w => c * ∫ a, ‖f (w, a)‖ ^ q ∂ν) μ :=
    hqp.integral_prod_left.const_mul c
  have hleft := integrable_norm_integral_rpow hq hf hqp
  calc
    _ ≤ (∫ w, c * ∫ a, ‖f (w, a)‖ ^ q ∂ν ∂μ) := integral_mono_ae hleft hbound hle
    _ = c * (∫ a, ∫ w, ‖f (w, a)‖ ^ q ∂μ ∂ν) := by
      rw [integral_const_mul, integral_integral_swap hqp]
    _ ≤ c * (∫ _ : A, M ∂ν) := mul_le_mul_of_nonneg_left
      (integral_mono_ae hqp.integral_prod_right (integrable_const M) hM) hc
    _ = _ := by
      rw [integral_const, smul_eq_mul]
      dsimp only [c]
      rw [← mul_assoc, div_mul_cancel₀ _ hm.ne']

/-- For a time interval of length `b - a`, the integrated drift has moment at most
`(b - a)^q` times its uniform moment bound. -/
theorem integral_norm_intervalIntegral_rpow_le {μ : Measure Ω} [SFinite μ]
    {a b : ℝ} (hab : a < b) {f : Ω × ℝ → E}
    {q M : ℝ} (hq : 1 ≤ q)
    (hf : Integrable f (μ.prod (volume.restrict (Ioc a b))))
    (hqp : Integrable (fun z => ‖f z‖ ^ q) (μ.prod (volume.restrict (Ioc a b))))
    (hM : ∀ᵐ s ∂(volume.restrict (Ioc a b)), (∫ w, ‖f (w, s)‖ ^ q ∂μ) ≤ M) :
    (∫ w, ‖∫ s in a..b, f (w, s)‖ ^ q ∂μ) ≤ (b - a) ^ q * M := by
  have hm : 0 < (volume.restrict (Ioc a b)).real univ := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
    exact sub_pos.mpr hab
  let : NeZero (volume.restrict (Ioc a b)) := ⟨fun h => by simp [h] at hm⟩
  simpa only [intervalIntegral.integral_of_le hab.le, measureReal_restrict_apply_univ,
    Real.volume_real_Ioc_of_le hab.le] using integral_norm_integral_rpow_le hq hf hqp hM

omit [NormedSpace ℝ E] in
/-- Uniform slice moments and joint measurability give product integrability. -/
theorem product_integrable_of_uniform_rpow {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure A} [IsFiniteMeasure ν] {F : Ω × A → E} {q M : ℝ} (hq : 1 ≤ q)
    (hF : AEStronglyMeasurable F (μ.prod ν))
    (hM : ∀ᵐ s ∂ν, Integrable (fun w ↦ ‖F (w, s)‖ ^ q) μ ∧
      (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ M) :
    Integrable F (μ.prod ν) ∧ Integrable (fun w ↦ ‖F w‖ ^ q) (μ.prod ν) := by
  let p (w : Ω × A) := ‖F w‖ ^ q
  have hq0 := zero_le_one.trans hq
  have hp0 (w : Ω × A) : 0 ≤ p w := Real.rpow_nonneg (norm_nonneg _) _
  have hp : AEStronglyMeasurable p (μ.prod ν) :=
    ((Real.continuous_rpow_const hq0).comp continuous_norm).comp_aestronglyMeasurable hF
  have hInt : Integrable (fun s ↦ ∫ w, p (w, s) ∂μ) ν := by
    apply (integrable_const M).mono' hp.prod_swap.integral_prod_right'
    filter_upwards [hM] with s hs
    change ‖∫ w, p (w, s) ∂μ‖ ≤ M
    rw [Real.norm_of_nonneg (integral_nonneg fun w ↦ hp0 (w, s))]
    exact hs.2
  have hpI : Integrable p (μ.prod ν) := by
    refine (integrable_prod_iff' hp).2 ⟨hM.mono (fun _ hs ↦ hs.1), ?_⟩
    simpa only [Real.norm_of_nonneg (hp0 _)] using hInt
  refine ⟨(integrable_norm_iff hF).mp ?_, hpI⟩
  simpa only [Real.rpow_one] using integrable_norm_rpow_of_le hF zero_le_one hq0 hq hpI

/-- For jointly measurable paths on a finite measure space, the slice moment hypotheses
already imply the product integrability needed by the drift estimate. -/
theorem integral_norm_intervalIntegral_rpow_le_of_uniform_moment
    {μ : Measure Ω} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b) {f : Ω × ℝ → E}
    {q M : ℝ} (hq : 1 ≤ q)
    (hf : AEStronglyMeasurable f (μ.prod (volume.restrict (Ioc a b))))
    (hM : ∀ᵐ s ∂(volume.restrict (Ioc a b)),
      Integrable (fun w => ‖f (w, s)‖ ^ q) μ ∧ (∫ w, ‖f (w, s)‖ ^ q ∂μ) ≤ M) :
    (∫ w, ‖∫ s in a..b, f (w, s)‖ ^ q ∂μ) ≤ (b - a) ^ q * M := by
  obtain ⟨hfI, hpI⟩ := product_integrable_of_uniform_rpow hq hf hM
  exact integral_norm_intervalIntegral_rpow_le hab hq hfI hpI (hM.mono (fun _ hs => hs.2))

end C173
