/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Transfer of integral mass through a change whose output law has bounded density
(pl:5117–5122). -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem charge_mul_le_lintegral {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} {T : Ω × Ξ → Ω} (hT : Measurable T) {S : Set Ω} (hS : MeasurableSet S)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) (x : Ω) {p : ℝ≥0∞}
    (h : p ≤ ρ {u | T (x, u) ∈ S ∧ f x ≤ f (T (x, u))}) :
    p * f x ≤ ∫⁻ u, S.indicator f (T (x, u)) ∂ρ := by
  let A : Set Ξ := {u | T (x, u) ∈ S ∧ f x ≤ f (T (x, u))}
  have hTx : Measurable (fun u => T (x, u)) := hT.comp measurable_prodMk_left
  have hA : MeasurableSet A :=
    (hTx hS).inter (measurableSet_le measurable_const (hf.comp hTx))
  calc
    p * f x ≤ ρ A * f x := mul_le_mul_left h _
    _ = ∫⁻ _ in A, f x ∂ρ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ u in A, S.indicator f (T (x, u)) ∂ρ :=
      setLIntegral_mono' hA fun u hu => by
        rw [indicator_of_mem hu.1]
        exact hu.2
    _ ≤ ∫⁻ u, S.indicator f (T (x, u)) ∂ρ :=
      lintegral_mono' Measure.restrict_le_self le_rfl

/-- Charge transfer through a change of bounded density (pl:5117–5122): if from almost every
point of `E` the change lands in `S` without decreasing `f` with probability at least `p`, then
`∫_E f ≤ (C/p) ∫_S f`. -/
theorem setLIntegral_le_of_change {Ξ : Type*} [MeasurableSpace Ξ] {μ : Measure Ω}
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {T : Ω × Ξ → Ω} (hT : Measurable T) {C : ℝ≥0∞}
    (hmap : (μ.prod ρ).map T ≤ C • μ) {E S : Set Ω} (hE : MeasurableSet E) (hS : MeasurableSet S)
    {f : Ω → ℝ≥0∞} (hf : Measurable f) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hcharge : ∀ᵐ x ∂μ, x ∈ E → p ≤ ρ {u | T (x, u) ∈ S ∧ f x ≤ f (T (x, u))}) :
    ∫⁻ x in E, f x ∂μ ≤ C / p * ∫⁻ x in S, f x ∂μ := by
  by_cases hptop : p = ⊤
  · have hnot : ∀ᵐ x ∂μ, x ∉ E := hcharge.mono fun x hx hxE =>
      (not_le_of_gt (measure_lt_top ρ _) (hptop ▸ hx hxE)).elim
    have hnull : μ E = 0 := by
      change μ {x | x ∈ E} = 0
      simpa only [ae_iff, not_not] using hnot
    rw [Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
    exact zero_le
  have hSf : Measurable (S.indicator f) := hf.indicator hS
  have hbound : p * (∫⁻ x in E, f x ∂μ) ≤ C * (∫⁻ x in S, f x ∂μ) := calc
    p * (∫⁻ x in E, f x ∂μ) = ∫⁻ x in E, p * f x ∂μ := (lintegral_const_mul p hf).symm
    _ ≤ ∫⁻ x in E, ∫⁻ u, S.indicator f (T (x, u)) ∂ρ ∂μ :=
      setLIntegral_mono_ae' hE <| hcharge.mono fun x hx hxE =>
        charge_mul_le_lintegral hT hS hf x (hx hxE)
    _ ≤ ∫⁻ x, ∫⁻ u, S.indicator f (T (x, u)) ∂ρ ∂μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ z, S.indicator f (T z) ∂(μ.prod ρ) :=
      (lintegral_prod _ (hSf.comp hT).aemeasurable).symm
    _ = ∫⁻ y, S.indicator f y ∂((μ.prod ρ).map T) := (lintegral_map hSf hT).symm
    _ ≤ ∫⁻ y, S.indicator f y ∂(C • μ) := lintegral_mono' hmap le_rfl
    _ = C * (∫⁻ x in S, f x ∂μ) := by
      rw [lintegral_smul_measure, lintegral_indicator hS, smul_eq_mul]
  calc
    (∫⁻ x in E, f x ∂μ) = p⁻¹ * (p * ∫⁻ x in E, f x ∂μ) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel hp0 hptop, one_mul]
    _ ≤ p⁻¹ * (C * ∫⁻ x in S, f x ∂μ) := mul_le_mul_right hbound _
    _ = C / p * ∫⁻ x in S, f x ∂μ := by rw [ENNReal.div_eq_inv_mul, mul_assoc]

end FPPCurvature
