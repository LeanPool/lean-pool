/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Probability.ExponentialAgreement
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianWrongExitRate
import Mathlib.Tactic

/-! # Brownian wrong exit probability -/

@[expose] public section

open MeasureTheory

namespace PathLaws.LastPassage

private theorem probability_of_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (A B : Ω → ℝ) (t x y c : ℝ) (hAB : A =ᵐ[μ.restrict E] B)
    (hA : Integrable (fun z => Real.exp (t * A z)) μ)
    (hB : Integrable (fun z => Real.exp (-t * B z)) μ)
    (hAx : (∫ z, Real.exp (t * A z) ∂μ) ≤ Real.exp x)
    (hBy : (∫ z, Real.exp (-t * B z) ∂μ) ≤ Real.exp y)
    (hxy : x + y ≤ 2 * c) : μ.real E ≤ Real.exp c := by
  -- Agreement and Cauchy–Schwarz give the squared probability bound.
  have hs := PathLaws.measure_real_sq_le_integral_exp_mul_of_ae_eq μ hE A B t hAB hA hB
  -- Combine the two moment estimates and then take the positive square root.
  have hm : (μ.real E) ^ 2 ≤ (Real.exp c) ^ 2 := by
    calc
      _ ≤ (∫ z, Real.exp (t * A z) ∂μ) *
          (∫ z, Real.exp (-t * B z) ∂μ) := hs
      _ ≤ Real.exp x * Real.exp y := mul_le_mul hAx hBy
        (integral_nonneg (fun z => (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = Real.exp (x + y) := (Real.exp_add x y).symm
      _ ≤ Real.exp (2 * c) := Real.exp_le_exp.mpr hxy
      _ = (Real.exp c) ^ 2 := by rw [show 2 * c = c + c by ring, Real.exp_add]; ring
  nlinarith only [hm, measureReal_nonneg (μ := μ) (s := E), Real.exp_pos c]

/-- The below-characteristic probability estimate from Brownian tail route, step 3. -/
theorem brownian_wrong_exit_probability_below {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (A B : Ω → ℝ) {T α δ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ) (hδα : δ ≤ α / 2)
    (hAB : A =ᵐ[μ.restrict E] B)
    (hA : Integrable (fun z => Real.exp (δ / 4 * A z)) μ)
    (hB : Integrable (fun z => Real.exp (-(δ / 4) * B z)) μ)
    (hAx : (∫ z, Real.exp (δ / 4 * A z) ∂μ) ≤
      Real.exp (∫ u in (α - δ + δ / 4)..(α - δ + 2 * (δ / 4)),
        T * u + T * α ^ 2 / u))
    (hBy : (∫ z, Real.exp (-(δ / 4) * B z) ∂μ) ≤
      Real.exp (-(∫ u in (α - δ)..(α - δ + δ / 4), T * u + T * α ^ 2 / u))) :
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u) volume
      (α - δ) (α - δ + δ / 4) ∧
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u) volume
      (α - δ + δ / 4) (α - δ + 2 * (δ / 4)) ∧
    μ.real E ≤ Real.exp (-T * δ ^ 3 / (128 * α)) := by
  refine ⟨(brownian_wrong_exit_rate_below hT hα hδ hδα).1,
    (brownian_wrong_exit_rate_below hT hα hδ hδα).2.1, ?_⟩
  -- The rate comparison supplies the loss for the adjacent intervals.
  have hr := (brownian_wrong_exit_rate_below hT hα hδ hδα).2.2
  apply probability_of_moments μ hE A B (δ / 4) _ _ _ hAB hA hB hAx hBy
  have heq : 2 * (-T * δ ^ 3 / (128 * α)) = -T * δ ^ 3 / (64 * α) := by ring
  linarith only [hr, heq]

/-- The above-characteristic probability estimate from Brownian tail route, step 3. -/
theorem brownian_wrong_exit_probability_above {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E)
    (A B : Ω → ℝ) {T α δ : ℝ}
    (hT : 0 < T) (hα : 0 < α) (hδ : 0 < δ) (hδα : δ ≤ α / 2)
    (hAB : A =ᵐ[μ.restrict E] B)
    (hA : Integrable (fun z => Real.exp (δ / 4 * A z)) μ)
    (hB : Integrable (fun z => Real.exp (-(δ / 4) * B z)) μ)
    (hAx : (∫ z, Real.exp (δ / 4 * A z) ∂μ) ≤
      Real.exp (∫ u in (α + δ - 2 * (δ / 4))..(α + δ - δ / 4),
        T * u + T * α ^ 2 / u))
    (hBy : (∫ z, Real.exp (-(δ / 4) * B z) ∂μ) ≤
      Real.exp (-(∫ u in (α + δ - δ / 4)..(α + δ), T * u + T * α ^ 2 / u))) :
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u) volume
      (α + δ - 2 * (δ / 4)) (α + δ - δ / 4) ∧
    IntervalIntegrable (fun u : ℝ => T * u + T * α ^ 2 / u) volume
      (α + δ - δ / 4) (α + δ) ∧
    μ.real E ≤ Real.exp (-T * δ ^ 3 / (128 * α)) := by
  refine ⟨(brownian_wrong_exit_rate_above hT hα hδ hδα).1,
    (brownian_wrong_exit_rate_above hT hα hδ hδα).2.1, ?_⟩
  -- The upper comparison reverses the order of the two intervals.
  have hr := (brownian_wrong_exit_rate_above hT hα hδ hδα).2.2
  apply probability_of_moments μ hE A B (δ / 4) _ _ _ hAB hA hB hAx hBy
  have heq : 2 * (-T * δ ^ 3 / (128 * α)) = -T * δ ^ 3 / (64 * α) := by ring
  linarith only [hr, heq]

end PathLaws.LastPassage
