/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Airy.Vertical.GaussianLine
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Gaussian bounds for the differentiated Airy integrands

All spectral derivatives use the same vertical line. A radial bound on the
complex spectral parameter gives a Gaussian with a polynomial prefactor.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace KPZDirectedLandscape.Airy

/-- The point with imaginary coordinate `t` on the unit Airy line. -/
noncomputable def airyUnitPoint (t : ℝ) : ℂ := 1 + (t : ℂ) * Complex.I

/-- The unit-line integrand for the `k`th spectral derivative. -/
noncomputable def airyUnitMoment (k : ℕ) (w : ℂ) (t : ℝ) : ℂ :=
  (-airyUnitPoint t) ^ k *
    (Complex.exp (airyUnitPoint t ^ 3 / 3 - w * airyUnitPoint t) /
      (2 * (Real.pi : ℂ)))

theorem airy_unit_moment_zero_ofReal (x t : ℝ) :
    airyUnitMoment 0 (x : ℂ) t = airyVerticalIntegrand ⟨1, zero_lt_one⟩ x t := by
  simp only [airyUnitMoment, pow_zero, one_mul, airyUnitPoint]
  norm_num [airyVerticalIntegrand]

theorem airy_unit_exponent_re (w : ℂ) (t : ℝ) :
    (airyUnitPoint t ^ 3 / 3 - w * airyUnitPoint t).re =
      1 / 3 - t ^ 2 - w.re + w.im * t := by
  have hc := airy_vertical_exponent_re 1 0 t
  change (airyUnitPoint t ^ 3 / 3 - ((0 : ℝ) : ℂ) * airyUnitPoint t).re = _ at hc
  simp only [Complex.ofReal_zero, zero_mul, sub_zero, one_pow, one_mul] at hc
  have hre : (airyUnitPoint t).re = 1 := by simp [airyUnitPoint, Complex.mul_re]
  have him : (airyUnitPoint t).im = t := by simp [airyUnitPoint, Complex.mul_im]
  rw [Complex.sub_re, hc, Complex.mul_re, hre, him]
  ring

theorem continuous_airyUnitMoment (k : ℕ) (w : ℂ) : Continuous (airyUnitMoment k w) := by
  unfold airyUnitMoment airyUnitPoint
  fun_prop

theorem airy_unit_point_norm_le (t : ℝ) : ‖airyUnitPoint t‖ ≤ 1 + |t| := by
  unfold airyUnitPoint
  simpa only [norm_one, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs] using norm_add_le (1 : ℂ) ((t : ℂ) * Complex.I)

theorem airy_unit_moment_norm (k : ℕ) (w : ℂ) (t : ℝ) :
    ‖airyUnitMoment k w t‖ =
      ‖airyUnitPoint t‖ ^ k *
        (Real.exp (1 / 3 - t ^ 2 - w.re + w.im * t) / (2 * Real.pi)) := by
  rw [airyUnitMoment, norm_mul, norm_pow, norm_neg, norm_div, Complex.norm_exp,
    airy_unit_exponent_re, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

theorem integrable_airy_gaussian_moment (k : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun t : ℝ ↦ (1 + |t|) ^ k * Real.exp (-b * t ^ 2)) volume := by
  have hpow : Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-b * t ^ 2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq hb
      (show (-1 : ℝ) < (k : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) k])
    simpa only [Real.rpow_natCast, Real.norm_eq_abs, norm_mul, norm_pow,
      Real.norm_of_nonneg (Real.exp_pos _).le] using h.norm
  have hbound := ((integrable_exp_neg_mul_sq hb).add hpow).const_mul ((2 : ℝ) ^ k)
  refine hbound.mono' (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
  have hp : (1 + |t|) ^ k ≤ (2 : ℝ) ^ k * (1 + |t| ^ k) := by
    rcases le_total |t| 1 with ht | ht
    · calc
        (1 + |t|) ^ k ≤ (2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (2 : ℝ) ^ k * (1 + |t| ^ k) :=
          le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg (abs_nonneg t) k])
    · calc
        (1 + |t|) ^ k ≤ (2 * |t|) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
        _ ≤ (2 : ℝ) ^ k * (1 + |t| ^ k) := by
          rw [mul_pow]
          gcongr
          exact le_add_of_nonneg_left zero_le_one
  rw [Real.norm_of_nonneg (by positivity)]
  change (1 + |t|) ^ k * Real.exp (-b * t ^ 2) ≤
    (2 : ℝ) ^ k * (Real.exp (-b * t ^ 2) + |t| ^ k * Real.exp (-b * t ^ 2))
  calc
    _ ≤ ((2 : ℝ) ^ k * (1 + |t| ^ k)) * Real.exp (-b * t ^ 2) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
    _ = _ := by ring

theorem airy_unit_moment_norm_le (k : ℕ) {B : ℝ} {w : ℂ} (hw : ‖w‖ ≤ B) (t : ℝ) :
    ‖airyUnitMoment k w t‖ ≤ (Real.exp (1 / 3 + B + B ^ 2 / 2) / (2 * Real.pi)) *
      ((1 + |t|) ^ k * Real.exp (-(1 / 2) * t ^ 2)) := by
  have hre : -w.re ≤ B :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm w).trans hw)
  have him : w.im ^ 2 ≤ B ^ 2 :=
    (sq_abs w.im ▸ pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm w).trans hw) 2)
  have hlin : w.im * t ≤ B ^ 2 / 2 + t ^ 2 / 2 := by
    nlinarith only [sq_nonneg (w.im - t), him]
  have he : 1 / 3 - t ^ 2 - w.re + w.im * t ≤
      (1 / 3 + B + B ^ 2 / 2) + (-(1 / 2) * t ^ 2) := by linarith only [hre, hlin]
  rw [airy_unit_moment_norm]
  calc
    _ ≤ (1 + |t|) ^ k *
        (Real.exp ((1 / 3 + B + B ^ 2 / 2) + (-(1 / 2) * t ^ 2)) / (2 * Real.pi)) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (airy_unit_point_norm_le t) _)
        (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr he) Real.two_pi_pos.le)
        (by positivity) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem integrable_airyUnitMoment (k : ℕ) (w : ℂ) : Integrable (airyUnitMoment k w) volume := by
  refine ((integrable_airy_gaussian_moment k (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Real.exp (1 / 3 + ‖w‖ + ‖w‖ ^ 2 / 2) / (2 * Real.pi))).mono'
    (continuous_airyUnitMoment k w).aestronglyMeasurable ?_
  exact Eventually.of_forall (airy_unit_moment_norm_le k le_rfl)

end KPZDirectedLandscape.Airy
