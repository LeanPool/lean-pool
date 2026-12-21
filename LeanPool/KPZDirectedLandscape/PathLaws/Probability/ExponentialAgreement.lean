/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Exponential agreement -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PathLaws

/-- Exponential comparison for observables agreeing on an event, as used in
Step 3 of the approved Brownian tail route. Cauchy–Schwarz bounds the squared
probability by the product of the positive and negative exponential moments. -/
theorem measure_real_sq_le_integral_exp_mul_of_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {E : Set Ω} (hE : MeasurableSet E) (A B : Ω → ℝ) (t : ℝ)
    (hAB : A =ᵐ[μ.restrict E] B)
    (hA : Integrable (fun x => Real.exp (t * A x)) μ)
    (hB : Integrable (fun x => Real.exp (-t * B x)) μ) :
    (μ.real E) ^ 2 ≤ (∫ x, Real.exp (t * A x) ∂μ) *
      (∫ x, Real.exp (-t * B x) ∂μ) := by
  let f := fun x => Real.sqrt (Real.exp (t * A x))
  let g := fun x => Real.sqrt (Real.exp (-t * B x))
  -- The square-root exponentials belong to L² on the event.
  have hf_sq : (fun x => f x ^ 2) = fun x => Real.exp (t * A x) := by
    funext x
    exact Real.sq_sqrt (Real.exp_pos _).le
  have hg_sq : (fun x => g x ^ 2) = fun x => Real.exp (-t * B x) := by
    funext x
    exact Real.sq_sqrt (Real.exp_pos _).le
  have hf : MemLp f 2 (μ.restrict E) :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        hA.restrict.aestronglyMeasurable)).2 (hf_sq ▸ hA.restrict)
  have hg : MemLp g 2 (μ.restrict E) :=
    (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable
        hB.restrict.aestronglyMeasurable)).2 (hg_sq ▸ hB.restrict)
  -- Agreement makes the product identically one almost everywhere on E.
  have hprod : (fun x => f x * g x) =ᵐ[μ.restrict E] fun _ => (1 : ℝ) := by
    filter_upwards [hAB] with x hx
    dsimp [f, g]
    rw [hx, ← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp only [← add_mul, add_neg_cancel, zero_mul, Real.exp_zero, Real.sqrt_one]
  have hmass : (∫ x, f x * g x ∂μ.restrict E) = μ.real E := by
    rw [integral_congr_ae hprod, ← integral_indicator hE,
      integral_indicator_const 1 hE, smul_eq_mul, mul_one]
  -- Cauchy–Schwarz for the restricted measure.
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ.restrict E) (f := f) (g := g) (p := 2) (q := 2)
    (by rw [Real.holderConjugate_iff]; norm_num : Real.HolderConjugate 2 2)
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg _))
    (Filter.Eventually.of_forall (fun x => Real.sqrt_nonneg _))
    (by simpa only [ENNReal.ofReal_ofNat] using hf)
    (by simpa only [ENNReal.ofReal_ofNat] using hg)
  simp only [Real.rpow_two, hf_sq, hg_sq, hmass] at hcs
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
  have hposA := integral_nonneg (μ := μ.restrict E) (fun x => (Real.exp_pos (t * A x)).le)
  have hposB := integral_nonneg (μ := μ.restrict E) (fun x => (Real.exp_pos (-t * B x)).le)
  have hsquare : (μ.real E) ^ 2 ≤
      (∫ x in E, Real.exp (t * A x) ∂μ) *
      (∫ x in E, Real.exp (-t * B x) ∂μ) := by
    have hs := mul_self_le_mul_self (measureReal_nonneg) hcs
    rw [← pow_two, ← pow_two, mul_pow, Real.sq_sqrt hposA, Real.sq_sqrt hposB] at hs
    exact hs
  -- Nonnegativity bounds each restricted moment by its full moment.
  exact hsquare.trans (mul_le_mul
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)) hA)
    (integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)) hB)
    hposB (integral_nonneg (fun x => (Real.exp_pos _).le)))

end PathLaws
