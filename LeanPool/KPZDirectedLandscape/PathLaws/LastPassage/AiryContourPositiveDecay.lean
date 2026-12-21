/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright Scott Armstrong
SPDX-License-Identifier: Apache-2.0
Adapted from KPZDirectedLandscape/Airy/Decay/FixedLine.lean and
KPZDirectedLandscape/Airy/Decay/PositiveSaddle.lean at commit
9facc8a2301391f391fdee6c0897e3b1c270164c.
Local adaptations: use the native normalized real contour and its contour-shift
interface; the compact interval argument follows the Open Math OS draft.
License: docs/directed-landscape/ARMSTRONG-APACHE-2.0.txt
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryContourShift
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteAiryModeLimit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Airy contour positive decay -/

@[expose] public section

namespace PathLaws
open MeasureTheory
noncomputable section

/-- Armstrong's `Airy/Decay/FixedLine.lean`: on lines at least one, the
normalized Airy contour is bounded by the fixed unit Gaussian. -/
theorem airyContour_fixed_line_bound (c x : ℝ) (hc : 1 ≤ c) :
    Integrable (fun t : ℝ => Real.exp (-t ^ 2)) ∧
    Integrable (fun t : ℝ => (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
    |(2 * Real.pi)⁻¹ * ∫ t : ℝ, (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
      (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re| ≤
      Real.sqrt Real.pi / (2 * Real.pi) * Real.exp (c ^ 3 / 3 - c * x) := by
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  refine ⟨by simpa using integrable_exp_neg_mul_sq zero_lt_one,
    airyContour_integrable x, ?_⟩
  -- The shifted complex contour is absolutely integrable and has the same integral.
  have hv : airyVertical x 1 = fun t : ℝ => Complex.exp
      ((1 + (t : ℂ) * Complex.I)^3 / 3 - (x : ℂ) * (1 + (t : ℂ) * Complex.I)) := by
    funext t
    simp only [airyVertical, airyEntire, Complex.ofReal_one]
    congr 1
    norm_num
    ring
  have he : (2 * Real.pi)⁻¹ * ∫ t : ℝ, (Complex.exp
      ((1 + (t : ℂ) * Complex.I)^3 / 3 - (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re =
      (∫ t : ℝ, airyVertical x c t).re / (2 * Real.pi) := by
    simp_rw [← congrFun hv]
    change (2 * Real.pi)⁻¹ * (∫ t : ℝ, RCLike.re (airyVertical x 1 t)) = _
    rw [integral_re (integrable_airyVertical x zero_lt_one),
      (integral_airyVertical_eq x zero_lt_one hcpos).2.2]
    change (2 * Real.pi)⁻¹ * (∫ t : ℝ, airyVertical x c t).re = _
    ring
  -- Compare the shifted Gaussian with the unit Gaussian and evaluate the latter.
  have hg : (∫ t : ℝ, Real.exp (-c * t ^ 2)) ≤ Real.sqrt Real.pi := by
    have hu : (∫ t : ℝ, Real.exp (-(1 : ℝ) * t ^ 2)) = Real.sqrt Real.pi := by
      rw [integral_gaussian, div_one]
    rw [← hu]
    exact integral_mono (integrable_exp_neg_mul_sq hcpos)
      (integrable_exp_neg_mul_sq zero_lt_one) fun t => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hc) (sq_nonneg t))
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  rw [he, abs_div, abs_of_pos hpi]
  calc
    _ ≤ (∫ t : ℝ, ‖airyVertical x c t‖) / (2 * Real.pi) :=
      div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm
        _)) hpi.le
    _ = Real.exp (c ^ 3 / 3 - c * x) * (∫ t : ℝ, Real.exp (-c * t ^ 2)) /
        (2 * Real.pi) := by
      simp_rw [norm_airyVertical, show ∀ t : ℝ, c ^ 3 / 3 - x * c - c * t ^ 2 =
        (c ^ 3 / 3 - c * x) + (-c * t ^ 2) from fun _ => by ring, Real.exp_add]
      rw [integral_const_mul]
    _ ≤ Real.exp (c ^ 3 / 3 - c * x) * Real.sqrt Real.pi / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (Real.exp_pos _).le) hpi.le
    _ = _ := by ring

private theorem airy_saddle_exponent {x : ℝ} (hx : 0 < x) :
    Real.sqrt x ^ 3 / 3 - Real.sqrt x * x = -(2 / 3) * x ^ (3 / 2 : ℝ) := by
  -- Express the real power at the positive saddle as x times its square root.
  have hp : x ^ (3 / 2 : ℝ) = Real.sqrt x * x := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hp, pow_succ, Real.sq_sqrt hx.le]
  ring

/-- Armstrong's `Airy/Decay/PositiveSaddle.lean`, DLMF 9.7.15: the
normalized Airy contour has uniform cubic exponential decay on the positive axis. -/
theorem airyContour_positive_saddle_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
      Integrable (fun t : ℝ => (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
        (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re) ∧
      |(2 * Real.pi)⁻¹ * ∫ t : ℝ, (Complex.exp ((1 + (t : ℂ) * Complex.I)^3 / 3 -
        (x : ℂ) * (1 + (t : ℂ) * Complex.I))).re| ≤
        C * Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
  let P : ℝ := Real.sqrt Real.pi / (2 * Real.pi)
  have hP : 0 < P := by
    dsimp [P]
    exact div_pos (Real.sqrt_pos.2 Real.pi_pos) (mul_pos (by norm_num) Real.pi_pos)
  refine ⟨max P (P * Real.exp 1), lt_of_lt_of_le hP (le_max_left _ _), ?_⟩
  intro x hx
  refine ⟨airyContour_integrable x, ?_⟩
  by_cases hxOne : 1 ≤ x
  · -- Place the contour at the saddle sqrt x.
    have hxPos : 0 < x := lt_of_lt_of_le zero_lt_one hxOne
    have hSaddle := (airyContour_fixed_line_bound (Real.sqrt x) x (Real.one_le_sqrt.mpr hxOne)).2.2
    change _ ≤ P * Real.exp (Real.sqrt x ^ 3 / 3 - Real.sqrt x * x) at hSaddle
    rw [airy_saddle_exponent hxPos] at hSaddle
    exact hSaddle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · -- On [0,1], the unit line and a larger constant give the same exponent.
    have hp : x ^ (3 / 2 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hx (le_of_not_ge hxOne)
        (by norm_num : 0 ≤ (3 / 2 : ℝ))
    have hFixed := (airyContour_fixed_line_bound 1 x le_rfl).2.2
    change _ ≤ P * Real.exp (1 ^ 3 / 3 - 1 * x) at hFixed
    calc
      _ ≤ P * Real.exp (1 / 3 - x) := by simpa only [one_pow, one_mul] using hFixed
      _ ≤ P * Real.exp (1 / 3) := by
        apply mul_le_mul_of_nonneg_left _ hP.le
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ (P * Real.exp 1) * Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hP.le
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ max P (P * Real.exp 1) * Real.exp (-(2 / 3 : ℝ) * x ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

end
end PathLaws
