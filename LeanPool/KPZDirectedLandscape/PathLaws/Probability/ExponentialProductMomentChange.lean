/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ExponentialProductTilt

/-! # Exponential product moment change -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws

/-- The exponential product density cancels the vertical sum in the tested
exponential, as in EJS, `PLMId`. The background law is unchanged. -/
theorem lintegral_exp_exponentialProduct_rate_change
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (F : Ω × (Fin n → ℝ) → ℝ) (hF : Measurable F) :
    (∫⁻ z, ENNReal.ofReal (Real.exp ((b - a) * F z))
        ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure b)))) =
      ENNReal.ofReal ((b / a) ^ n) *
        ∫⁻ z, ENNReal.ofReal (Real.exp ((b - a) * (F z - ∑ i, z.2 i)))
          ∂(ν.prod (Measure.pi (fun _ : Fin n => expMeasure a))) := by
  have := isProbabilityMeasure_expMeasure ha
  have := isProbabilityMeasure_expMeasure hb
  have hleft : Measurable (fun z => ENNReal.ofReal (Real.exp ((b - a) * F z))) := by
    fun_prop
  have hright : Measurable (fun z : Ω × (Fin n → ℝ) =>
      ENNReal.ofReal (Real.exp ((b - a) * (F z - ∑ i, z.2 i)))) := by
    fun_prop
  -- Tonelli leaves the unchanged background as the outer integral.
  rw [lintegral_prod _ hleft.aemeasurable, lintegral_prod _ hright.aemeasurable]
  -- Change rates in each vertical section and cancel the sum in the exponent.
  have hsection (ω : Ω) :
      (∫⁻ x, ENNReal.ofReal (Real.exp ((b - a) * F (ω, x)))
        ∂Measure.pi (fun _ : Fin n => expMeasure b)) =
      ENNReal.ofReal ((b / a) ^ n) *
        ∫⁻ x, ENNReal.ofReal (Real.exp ((b - a) * (F (ω, x) - ∑ i, x i)))
          ∂Measure.pi (fun _ : Fin n => expMeasure a) := by
    rw [lintegral_exponentialProduct_tilt n a b ha hb
      (fun x => ENNReal.ofReal (Real.exp ((b - a) * F (ω, x))))
      (hleft.comp (measurable_const.prodMk measurable_id) :
        Measurable (fun x => ENNReal.ofReal (Real.exp ((b - a) * F (ω, x)))))]
    have hcancel (x : Fin n → ℝ) :
        ENNReal.ofReal ((b / a) ^ n * Real.exp ((a - b) * ∑ i, x i)) *
          ENNReal.ofReal (Real.exp ((b - a) * F (ω, x))) =
        ENNReal.ofReal ((b / a) ^ n) *
          ENNReal.ofReal (Real.exp ((b - a) * (F (ω, x) - ∑ i, x i))) := by
      rw [ENNReal.ofReal_mul (pow_nonneg (div_nonneg hb.le ha.le) n), mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 3
      ring
    simp_rw [hcancel]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp_rw [hsection]
  -- The finite nonnegative rate factor can be pulled through the outer integral.
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end PathLaws
