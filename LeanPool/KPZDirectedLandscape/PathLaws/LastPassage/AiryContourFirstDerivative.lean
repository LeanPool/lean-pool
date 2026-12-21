/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright Scott Armstrong
SPDX-License-Identifier: Apache-2.0
Adapted from Airy/Derivatives/Differentiate.lean and GaussianMoments.lean
at commit 9facc8a2301391f391fdee6c0897e3b1c270164c. The spectral
parameter is restricted to the real line and the native contour is unnormalized.
License: docs/directed-landscape/ARMSTRONG-APACHE-2.0.txt
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourShift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv

/-! # Airy contour first derivative -/

@[expose] public section

namespace PathLaws
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

private theorem gaussian_first_moment :
    Integrable (fun t : ℝ => (1 + |t|) * Real.exp (-(1 : ℝ) * t ^ 2)) := by
  -- Combine the zeroth and first Gaussian moments.
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
    (show (-1 : ℝ) < (1 : ℝ) by norm_num)
  have h' : Integrable (fun t : ℝ => |t| * Real.exp (-(1 : ℝ) * t ^ 2)) := by
    simpa only [Real.rpow_one, Real.norm_eq_abs, norm_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le] using h.norm
  have hs := (integrable_exp_neg_mul_sq zero_lt_one).add h'
  change Integrable (fun t : ℝ => Real.exp (-(1 : ℝ) * t ^ 2) + |t| * Real.exp (-(1 : ℝ) * t ^ 2))
    at hs
  simpa only [add_mul, one_mul] using hs

private theorem point_derivative (x t : ℝ) :
    HasDerivAt (fun y : ℝ => airyVertical y 1 t)
      (-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t) x := by
  -- Differentiate the affine phase and then its exponential.
  let z : ℂ := 1 + (t : ℂ) * Complex.I
  have h : HasDerivAt (fun w : ℂ => ((1 / 3 : ℝ) : ℂ) * z ^ 3 - w * z)
      (-z) (x : ℂ) := by
    simpa only [id_eq, one_mul, zero_sub] using
      ((hasDerivAt_id (x : ℂ)).mul_const z).const_sub (((1 / 3 : ℝ) : ℂ) * z ^ 3)
  simpa only [airyVertical, airyEntire, Complex.ofReal_one, z, mul_comm] using h.cexp.comp_ofReal

/-- Armstrong's `Airy/Derivatives/Differentiate.lean`: differentiation of the
unit contour is justified by an integrable first Gaussian moment. -/
theorem hasDerivAt_airyVertical_integral (x : ℝ) :
    Integrable (airyVertical x 1) ∧
    Integrable (fun t : ℝ => -(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t) ∧
    HasDerivAt (fun y : ℝ => ∫ t : ℝ, airyVertical y 1 t)
      (∫ t : ℝ, -(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t) x := by
  let C : ℝ := Real.exp (1 / 3 - x + 1)
  let bound : ℝ → ℝ := fun t => C * ((1 + |t|) * Real.exp (-(1 : ℝ) * t ^ 2))
  have hb : Integrable bound := gaussian_first_moment.const_mul C
  have hcont (y : ℝ) : Continuous (airyVertical y 1) := by
    unfold airyVertical airyEntire
    fun_prop
  have hcont' (y : ℝ) : Continuous (fun t : ℝ =>
      -(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t) := by
    unfold airyVertical airyEntire
    fun_prop
  have hbound (t y : ℝ) (hy : y ∈ Metric.ball x 1) :
      ‖-(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t‖ ≤ bound t := by
    -- On the unit neighborhood the parameter changes the Gaussian constant only.
    have hy' : |y - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hy
    have hz : ‖(1 : ℂ) + (t : ℂ) * Complex.I‖ ≤ 1 + |t| := by
      simpa only [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs] using norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)
    rw [norm_mul, norm_neg, norm_airyVertical]
    have he : Real.exp (1 ^ 3 / 3 - y * 1 - 1 * t ^ 2) ≤
        C * Real.exp (-(1 : ℝ) * t ^ 2) := by
      dsimp [C]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have := neg_abs_le (y - x)
      nlinarith
    calc
      _ ≤ (1 + |t|) * (C * Real.exp (-(1 : ℝ) * t ^ 2)) :=
        mul_le_mul hz he (Real.exp_pos _).le (by positivity)
      _ = bound t := by dsimp [bound]; ring
  -- Apply dominated differentiation to the contour and its pointwise derivative.
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => airyVertical y 1 t)
    (F' := fun y t => -(1 + (t : ℂ) * Complex.I) * airyVertical y 1 t)
    (bound := bound) (Metric.ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hcont y).aestronglyMeasurable)
    (integrable_airyVertical x zero_lt_one) (hcont' x).aestronglyMeasurable
    (Eventually.of_forall hbound) hb
    (Eventually.of_forall fun t y _ => point_derivative y t)
  exact ⟨integrable_airyVertical x zero_lt_one, hd.1, hd.2⟩

/-- Armstrong's `Airy/Derivatives/Differentiate.lean`, restricted to the real
unit contour and normalized as in the Hermite Airy limit. -/
theorem hasDerivAt_airyContour (x : ℝ) :
    Integrable (fun t : ℝ => (airyVertical x 1 t).re) ∧
    Integrable (fun t : ℝ => (-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re) ∧
    HasDerivAt (fun y : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ, (airyVertical y 1 t).re)
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ,
        (-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re) x := by
  obtain ⟨hi, hd, hderiv⟩ := hasDerivAt_airyVertical_integral x
  refine ⟨hi.re, hd.re, ?_⟩
  -- Take real parts under both integrals and preserve the normalization.
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hderiv).const_mul ((2 * Real.pi)⁻¹)
  have he (y : ℝ) : (∫ t : ℝ, (airyVertical y 1 t).re) =
      (∫ t : ℝ, airyVertical y 1 t).re := integral_re (integrable_airyVertical y zero_lt_one)
  have he' : (∫ t : ℝ, (-(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re) =
      (∫ t : ℝ, -(1 + (t : ℂ) * Complex.I) * airyVertical x 1 t).re := integral_re hd
  simp_rw [he, he']
  simpa only [Function.comp_def, Complex.reCLM_apply] using hr

/-- The normalized physical contour derivative in the Hermite limit, from
Armstrong’s `Airy/Derivatives/Differentiate.lean`. Both integrands are integrable. -/
theorem hasDerivAt_airyContour_physical (x : ℝ) :
    Integrable (fun t : ℝ => (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    Integrable (fun t : ℝ => (-(1 + (t : ℂ) * Complex.I) *
      Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    HasDerivAt (fun y : ℝ => (2 * Real.pi)⁻¹ * ∫ t : ℝ,
      (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (y : ℂ) * (1 + (t : ℂ) * Complex.I))).re)
      ((2 * Real.pi)⁻¹ * ∫ t : ℝ, (-(1 + (t : ℂ) * Complex.I) *
      Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) x := by
  -- Rewrite the unit vertical line in the physical contour notation.
  have hv (y : ℝ) : airyVertical y 1 = fun t : ℝ => Complex.exp
      ((1 + (t : ℂ) * Complex.I)^3 / 3 - (y : ℂ) * (1 + (t : ℂ) * Complex.I)) := by
    funext t
    simp only [airyVertical, airyEntire, Complex.ofReal_one]
    congr 1
    norm_num
    ring
  simpa only [hv] using hasDerivAt_airyContour x

end
end PathLaws
