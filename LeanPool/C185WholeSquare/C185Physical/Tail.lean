/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-! The exact local tail law and its consequences for truncated height integrals. -/

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace C185Physical

/-- The only material data: supported heights, positive tail slope, and the exact local CDF. -/
structure LinearTail (μ : Measure ℝ) (c r : ℝ) : Prop where
  supported : ∀ᵐ x ∂μ, x ∈ Ioc (0 : ℝ) 1
  slope : 0 < c
  radius : 0 < r
  cdf : ∀ {x : ℝ}, 0 ≤ x → x ≤ r → μ (Iic x) = ENNReal.ofReal (c*x)

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] {c r : ℝ}

/-- Local equality of measures obtained from the CDF, not an input density hypothesis. -/
theorem lower_restriction (H : LinearTail μ c r) {a : ℝ} (_ha : 0 ≤ a) (har : a ≤ r) :
    μ.restrict (Iio a) = ENNReal.ofReal c • volume.restrict (Ioc 0 a) := by
  rw [restrict_Iio_eq_restrict_Iic]
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, smul_apply,
    Measure.restrict_apply measurableSet_Iic, inter_comm, Ioc_inter_Iic, Real.volume_Ioc]
  change μ (Iic (min t a)) = ENNReal.ofReal c * ENNReal.ofReal (min a t - 0)
  rw [sub_zero, min_comm a t]
  by_cases hv : 0 ≤ min t a
  · rw [H.cdf hv ((min_le_right ..).trans har), ENNReal.ofReal_mul H.slope.le]
  · have hz := H.cdf (x := 0) le_rfl H.radius.le
    simp only [mul_zero, ENNReal.ofReal_zero] at hz
    rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hv), mul_zero]
    exact le_antisymm ((measure_mono (Iic_subset_Iic.mpr (le_of_not_ge hv))).trans_eq hz) bot_le

omit [IsProbabilityMeasure μ] in
theorem strict_cdf (H : LinearTail μ c r) {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
    μ.real (Iio a) = c*a := by
  rw [measureReal_def, measure_congr Iio_ae_eq_Iic, H.cdf ha har,
    ENNReal.toReal_ofReal (mul_nonneg H.slope.le ha)]

/-- Every truncated raw moment on the linear tail is an explicit monomial. -/
theorem lower_moment (H : LinearTail μ c r) {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) (k : ℕ) :
    (∫ x in Iio a, x^k ∂μ) = c*a^(k+1)/(k+1) := by
  rw [lower_restriction H ha har, integral_smul_measure, ENNReal.toReal_ofReal H.slope.le,
    ← intervalIntegral.integral_of_le ha, integral_pow]
  simp
  ring

omit [NullSingletonClass μ] in
theorem moment_integrable (H : LinearTail μ c r) (k : ℕ) : Integrable (fun x : ℝ => x^k) μ := by
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [H.supported] with x hx
  simpa [Real.norm_eq_abs, abs_of_nonneg hx.1.le] using pow_le_one₀ hx.1.le hx.2 (n := k)
end C185Physical
