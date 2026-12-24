/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.HyperbolicChord
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Midpoint doubling on the product of the geometric-mean carriers

The coordinates are the reversed past followed by the future. The two signed
variables enter the product integrand as future minus past.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace C201.AppendixB

private theorem sinhc_nonneg (t : ℝ) : 0 ≤ sinhc t := by
  have h :=
    monotoneOn_sinhc (show 0 ∈ Set.Ici (0 : ℝ) from le_rfl)
      (show |t| ∈ Set.Ici (0 : ℝ) from abs_nonneg t) (abs_nonneg t)
  rw [sinhc_zero, sinhc_abs] at h
  exact zero_le_one.trans h

private theorem abs_sinh_le_cosh (t : ℝ) : |Real.sinh t| ≤ Real.cosh t := by
  rw [Real.abs_sinh, ← Real.cosh_abs (x := t)]
  exact (Real.sinh_lt_cosh (x := |t|)).le

/-- With normalized hyperbolic likelihood densities and a finite weighted second
moment, the two-leg weighted displacement is integrable and is bounded by twice
the one-leg moment minus twice the square of the signed weighted first moment. -/
theorem midpointDoubling_integral {α : Type*} [MeasurableSpace α] (carrier : Measure α)
    [IsFiniteMeasure carrier] (N Z : α → ℝ) (hN : Measurable N) (hZ : Measurable Z)
    (hC : Integrable (fun x => Real.cosh (N x)) carrier)
    (hCnorm : (∫ x, Real.cosh (N x) ∂carrier) = 1)
    (hSnorm : (∫ x, Real.sinh (N x) ∂carrier) = 0)
    (hZ₂ : Integrable (fun x => Real.cosh (N x) * Z x ^ 2) carrier) :
    Integrable (fun p : α × α => sinhc (N p.2 - N p.1) * (Z p.2 - Z p.1) ^ 2)
        (carrier.prod carrier) ∧
      (∫ p : α × α, sinhc (N p.2 - N p.1) * (Z p.2 - Z p.1) ^ 2 ∂(carrier.prod carrier)) ≤
        2 * (∫ x, sinhc (N x) * Z x ^ 2 ∂carrier) -
          2 * (∫ x, sinhc (N x) * Z x ∂carrier) ^ 2 := by
  let C : α → ℝ := fun x => Real.cosh (N x)
  let S : α → ℝ := fun x => Real.sinh (N x)
  let c₂ : α → ℝ := fun x => sinhc (N x) * Z x ^ 2
  let d₂ : α → ℝ := fun x => deriv sinhc (N x) * Z x ^ 2
  let c₁ : α → ℝ := fun x => sinhc (N x) * Z x
  change Integrable C carrier at hC
  change (∫ x, C x ∂carrier) = 1 at hCnorm
  change (∫ x, S x ∂carrier) = 0 at hSnorm
  change Integrable (fun x => C x * Z x ^ 2) carrier at hZ₂
  have hcMeas := continuous_sinhc.measurable.comp hN
  have hS : Integrable S carrier :=
    hC.mono' (Real.continuous_sinh.measurable.comp hN).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        simpa only [S, C, Real.norm_eq_abs] using abs_sinh_le_cosh (N x))
  have hc₂ : Integrable c₂ carrier :=
    hZ₂.mono_nonneg ((show Measurable c₂ from hcMeas.mul (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun x => mul_nonneg (sinhc_nonneg _) (sq_nonneg _))
      (Eventually.of_forall fun x =>
        mul_le_mul_of_nonneg_right (sinhc_le_cosh (N x)) (sq_nonneg _))
  have hd₂ : Integrable d₂ carrier := by
    have hdMeas := (measurable_deriv sinhc).comp hN
    refine
      hZ₂.mono' ((show Measurable d₂ from hdMeas.mul (by fun_prop)).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
    simp only [d₂, C, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (Z x))]
    exact
      mul_le_mul_of_nonneg_right ((abs_deriv_sinhc_le _).trans (sinhc_le_cosh _))
        (sq_nonneg _)
  have hc₁ : Integrable c₁ carrier := by
    refine
      (hC.add hZ₂).mono' (hcMeas.mul hZ).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
    change ‖sinhc (N x) * Z x‖ ≤ C x + C x * Z x ^ 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sinhc_nonneg _), ← mul_one_add]
    have hz : |Z x| ≤ 1 + Z x ^ 2 := by
      rw [← sq_abs]
      nlinarith [sq_nonneg (|Z x| - 1)]
    exact mul_le_mul (sinhc_le_cosh _) hz (abs_nonneg _) (Real.cosh_pos _).le
  let L : α × α → ℝ := fun p => sinhc (N p.2 - N p.1) * (Z p.2 - Z p.1) ^ 2
  let A : α × α → ℝ := fun p => c₂ p.1 * C p.2 - d₂ p.1 * S p.2
  let B : α × α → ℝ := fun p => C p.1 * c₂ p.2 - S p.1 * d₂ p.2
  let E : α × α → ℝ := fun p => c₁ p.1 * c₁ p.2
  have aC := hc₂.mul_prod hC
  have aS := hd₂.mul_prod hS
  have bC := hC.mul_prod hc₂
  have bS := hS.mul_prod hd₂
  have hA : Integrable A (carrier.prod carrier) := aC.sub aS
  have hB : Integrable B (carrier.prod carrier) := bC.sub bS
  have hE : Integrable E (carrier.prod carrier) := hc₁.mul_prod hc₁
  have hR : Integrable (fun p => A p + B p - 2 * E p) (carrier.prod carrier) :=
    (hA.add hB).sub (hE.const_mul 2)
  have hLE (p : α × α) : L p ≤ A p + B p - 2 * E p := by
    have h := hyperbolicChord_secondVariation (N p.2) (N p.1) (Z p.2) (Z p.1)
    dsimp only [L, A, B, E, C, S, c₁, c₂, d₂]
    convert h using 1
    ring
  have hLMeas : Measurable L := by
    dsimp only [L]
    apply Measurable.mul
    · exact
        continuous_sinhc.measurable.comp
          ((hN.comp measurable_snd).sub (hN.comp measurable_fst))
    · fun_prop
  have hL : Integrable L (carrier.prod carrier) :=
    hR.mono_nonneg hLMeas.aestronglyMeasurable
      (Eventually.of_forall fun p => mul_nonneg (sinhc_nonneg _) (sq_nonneg _))
      (Eventually.of_forall hLE)
  have hAeval : (∫ p, A p ∂(carrier.prod carrier)) = ∫ x, c₂ x ∂carrier := by
    dsimp only [A]
    rw [integral_sub aC aS, integral_prod_mul c₂ C, integral_prod_mul d₂ S, hCnorm, hSnorm]
    ring
  have hBeval : (∫ p, B p ∂(carrier.prod carrier)) = ∫ x, c₂ x ∂carrier := by
    dsimp only [B]
    rw [integral_sub bC bS, integral_prod_mul C c₂, integral_prod_mul S d₂, hCnorm, hSnorm]
    ring
  have hEeval : (∫ p, E p ∂(carrier.prod carrier)) = (∫ x, c₁ x ∂carrier) ^ 2 := by
    dsimp only [E]
    rw [integral_prod_mul c₁ c₁, pow_two]
  refine ⟨hL, (integral_mono hL hR hLE).trans_eq ?_⟩
  change
    (∫ p, A p + B p - 2 * E p ∂(carrier.prod carrier)) =
      2 * (∫ x, c₂ x ∂carrier) - 2 * (∫ x, c₁ x ∂carrier) ^ 2
  have hAB : Integrable (fun p => A p + B p) (carrier.prod carrier) := hA.add hB
  rw [integral_sub hAB (hE.const_mul 2), integral_add hA hB, integral_const_mul, hAeval,
    hBeval, hEeval]
  ring

end C201.AppendixB
