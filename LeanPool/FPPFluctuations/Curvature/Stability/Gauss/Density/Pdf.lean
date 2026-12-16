/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-! Smoothness and uniform derivative bounds for the centred Gaussian density. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

theorem contDiff_gaussianPDFReal (v : ℝ≥0) :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianPDFReal 0 v) := by
  rw [gaussianPDFReal_def]
  fun_prop

private theorem density_poly_tendsto_zero (p : Polynomial ℝ) :
    Tendsto (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2 / 2))) (cocompact ℝ) (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add, add_mul, add_zero] using hp.add hq
  | monomial n a =>
    have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact
      (a := 1 / 2) (by norm_num) (n : ℝ)).const_mul |a|
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert h using 1
    · ext x
      simp only [Real.norm_eq_abs, Polynomial.eval_monomial, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos _),
        Real.rpow_natCast]
      rw [mul_assoc]
      congr 2
      ring_nf
    · simp

private theorem density_hermite_bounded (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ x : ℝ,
      |Polynomial.aeval x (Polynomial.hermite k) * Real.exp (-(x ^ 2 / 2))| ≤ B := by
  let p : Polynomial ℝ := (Polynomial.hermite k).map (algebraMap ℤ ℝ)
  let f : ℝ → ℝ := fun x => |p.eval x * Real.exp (-(x ^ 2 / 2))|
  have hc : Continuous f := by dsimp [f]; fun_prop
  have ht : Tendsto f (cocompact ℝ) (𝓝 0) := by
    simpa only [abs_zero] using (density_poly_tendsto_zero p).abs
  obtain ⟨K, hK, hsmall⟩ := mem_cocompact.mp (ht (Iio_mem_nhds one_pos))
  obtain ⟨B, hB⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _), fun x => ?_⟩
  have hb : f x ≤ max 1 B := by
    by_cases hx : x ∈ K
    · exact (hB (mem_image_of_mem f hx)).trans (le_max_right _ _)
    · exact (show f x < 1 from hsmall hx).le.trans (le_max_left _ _)
  simpa only [f, p, Polynomial.eval_map, Polynomial.aeval_def, Polynomial.eval₂_at_apply] using hb

theorem exists_abs_iteratedDeriv_gaussianPDFReal_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ≥0, v ≠ 0 → ∀ x : ℝ,
      |iteratedDeriv k (gaussianPDFReal 0 v) x| ≤ C * (v : ℝ) ^ (-((k : ℝ) + 1) / 2) := by
  obtain ⟨B, hB, hbound⟩ := density_hermite_bounded k
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ * B, by positivity, ?_⟩
  intro v hv x
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  let a := (Real.sqrt (v : ℝ))⁻¹
  let b := (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹
  let f : ℝ → ℝ := fun y => Real.exp (-(y ^ 2 / 2))
  have hpdf : gaussianPDFReal 0 v = fun y => b * f (a * y) := by
    ext y
    rw [gaussianPDFReal_def]
    simp only [sub_zero, a, b, f, mul_pow, inv_pow, Real.sq_sqrt hv'.le]
    congr 2
    field_simp
  have hf : ContDiff ℝ k f := by dsimp [f]; fun_prop
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  rw [hpdf, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf,
    iteratedDeriv_eq_iterate]
  dsimp only [f]
  rw [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
  rw [abs_mul, abs_of_nonneg hb, abs_mul, abs_of_nonneg (pow_nonneg ha _),
    mul_assoc ((-1 : ℝ) ^ k), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  calc
    b * (a ^ k * |Polynomial.aeval (a * x) (Polynomial.hermite k) *
        Real.exp (-((a * x) ^ 2 / 2))|) ≤ b * (a ^ k * B) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound _) (pow_nonneg ha _)) hb
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * B * (v : ℝ) ^ (-((k : ℝ) + 1) / 2) := by
      have he : -((k : ℝ) + 1) / 2 = -(1 / 2 : ℝ) + -(1 / 2 : ℝ) * k := by ring
      rw [he, Real.rpow_add hv', Real.rpow_mul_natCast hv'.le,
        Real.rpow_neg hv'.le, ← Real.sqrt_eq_rpow]
      dsimp only [b, a]
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), mul_inv]
      ring

end FPPCurvature
