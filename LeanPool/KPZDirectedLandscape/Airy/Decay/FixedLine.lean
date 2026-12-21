/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.Ai
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Airy decay from the unit vertical line

On any line with real part at least one, the unit Gaussian bounds the
quadratic part of the integrand norm. The unit line gives an exponential
bound valid on the entire real axis.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

private theorem norm_airyVerticalIntegrand_eq_gaussian (a : Ioi (0 : ℝ)) (x t : ℝ) :
    ‖airyVerticalIntegrand a x t‖ =
      Real.exp (a.val ^ 3 / 3 - a.val * x) / (2 * Real.pi) *
        Real.exp (-a.val * t ^ 2) := by
  unfold airyVerticalIntegrand
  rw [norm_div, Complex.norm_exp, airy_vertical_exponent_re]
  have hden : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hden, Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le, sub_eq_add_neg,
    Real.exp_add, neg_mul]
  ring

/-- On lines with real part at least one, the Gaussian prefactor is bounded
by its value on the unit line. -/
theorem abs_airyAi_le_gaussian_line (a : Ioi (0 : ℝ)) (ha : 1 ≤ a.val) (x : ℝ) :
    |airyAi x| ≤ Real.sqrt Real.pi / (2 * Real.pi) *
      Real.exp (a.val ^ 3 / 3 - a.val * x) := by
  have hGaussian :
      (∫ t : ℝ, Real.exp (-a.val * t ^ 2)) ≤ Real.sqrt Real.pi := by
    have hUnit : (∫ t : ℝ, Real.exp (-(1 : ℝ) * t ^ 2)) = Real.sqrt Real.pi := by
      rw [integral_gaussian, div_one]
    rw [← hUnit]
    refine integral_mono (integrable_exp_neg_mul_sq a.property)
      (integrable_exp_neg_mul_sq zero_lt_one) fun t ↦ Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg t)
  calc
    |airyAi x| = ‖∫ t, airyVerticalIntegrand a x t‖ := by
      rw [airyAi_vertical, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∫ t, ‖airyVerticalIntegrand a x t‖ :=
      norm_integral_le_integral_norm _
    _ = (Real.exp (a.val ^ 3 / 3 - a.val * x) / (2 * Real.pi)) *
          ∫ t : ℝ, Real.exp (-a.val * t ^ 2) := by
      simp_rw [norm_airyVerticalIntegrand_eq_gaussian]
      rw [integral_const_mul]
    _ ≤ (Real.exp (a.val ^ 3 / 3 - a.val * x) / (2 * Real.pi)) * Real.sqrt Real.pi :=
      mul_le_mul_of_nonneg_left hGaussian (div_nonneg (Real.exp_pos _).le Real.two_pi_pos.le)
    _ = _ := by ring

/-- The unit vertical line gives an exponential bound for every real argument. -/
theorem abs_airyAi_le_exp : ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, |airyAi x| ≤ C * Real.exp (-x) := by
  refine ⟨Real.sqrt Real.pi / (2 * Real.pi) * Real.exp (1 / 3), ?_, fun x ↦ ?_⟩
  · exact mul_pos (div_pos (Real.sqrt_pos.2 Real.pi_pos) Real.two_pi_pos) (Real.exp_pos _)
  · calc
      |airyAi x| ≤ Real.sqrt Real.pi / (2 * Real.pi) * Real.exp (1 / 3 - x) := by
        simpa only [one_pow, one_mul] using
          abs_airyAi_le_gaussian_line ⟨1, zero_lt_one⟩ le_rfl x
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, mul_assoc]

end KPZDirectedLandscape.Airy
