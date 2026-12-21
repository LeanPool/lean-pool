/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.DiscreteS.Contours
public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Phase.Exponents
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.AiryRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The normalized contour uses the coordinate `z = 1 - 2w`. Its circle of
radius `√3/2` surrounds `z = 1` and excludes `z = -1`. The two Airy
segments meet the circle at unit-speed ray parameters `±1/2`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

/-- The discrete Airy factor divided by the lattice mesh width, with the variant chosen by `bar`.
The discrete Airy factor divided by the lattice mesh width, with the variant chosen by `bar`. -/
noncomputable def scaledDiscreteAiry (bar : Bool) (ε r : TASEP.Positive)
    (n : ℕ+) (y p : ℤ) : ℝ :=
  (Real.sqrt ε.val)⁻¹ *
    if bar then TASEP.discreteSBar (2 * r.val / (ε.val * Real.sqrt ε.val)) n y p
    else TASEP.discreteS (2 * r.val / (ε.val * Real.sqrt ε.val)) n y p

/-- Radius in the coordinate `z = 1 - 2w`. -/
noncomputable def deformCircleRadius : ℝ := Real.sqrt 3 / 2

/-- Endpoint angle of the upper ray on the normalized circle. -/
noncomputable def deformCircleAngle : ℝ := 5 * Real.pi / 6

theorem deformCircleRadius_sq : deformCircleRadius ^ 2 = 3 / 4 := by
  rw [deformCircleRadius, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem deformCircleRadius_pos : 0 < deformCircleRadius := by
  unfold deformCircleRadius
  positivity

theorem deformCircleRadius_lt_one : deformCircleRadius < 1 := by
  nlinarith [deformCircleRadius_sq, deformCircleRadius_pos]

theorem deformCircleAngle_pos : 0 < deformCircleAngle := by
  unfold deformCircleAngle
  positivity

theorem deformCircleAngle_lt_pi : deformCircleAngle < Real.pi := by
  unfold deformCircleAngle
  linarith [Real.pi_pos]

theorem deformCircle_cos_angle : Real.cos deformCircleAngle = -deformCircleRadius := by
  rw [deformCircleAngle, show 5 * Real.pi / 6 = -(Real.pi / 6) + Real.pi by ring,
    Real.cos_add_pi, Real.cos_neg, Real.cos_pi_div_six, deformCircleRadius]

theorem deformCircle_sin_angle : Real.sin deformCircleAngle = 1 / 2 := by
  rw [deformCircleAngle, show 5 * Real.pi / 6 = -(Real.pi / 6) + Real.pi by ring,
    Real.sin_add_pi, Real.sin_neg, neg_neg, Real.sin_pi_div_six]

theorem deformCircle_re (θ : ℝ) :
    (circleMap 1 deformCircleRadius θ).re = 1 + deformCircleRadius * Real.cos θ := by
  simp [circleMap, Complex.exp_re]

theorem deformCircle_norm_sq (θ : ℝ) :
    ‖circleMap 1 deformCircleRadius θ‖ ^ 2 =
      1 + deformCircleRadius ^ 2 + 2 * deformCircleRadius * Real.cos θ := by
  have hre := deformCircle_re θ
  have him : (circleMap 1 deformCircleRadius θ).im =
      deformCircleRadius * Real.sin θ := by
    simp [circleMap, Complex.exp_im]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  nlinarith only [congrArg (fun q : ℝ => deformCircleRadius ^ 2 * q)
    (Real.sin_sq_add_cos_sq θ)]

theorem deformCircle_far_re {θ : ℝ} (hθ : θ ∈ Icc (-deformCircleAngle) deformCircleAngle) :
    1 / 4 ≤ (circleMap 1 deformCircleRadius θ).re := by
  have hcos : -deformCircleRadius ≤ Real.cos θ := by
    rw [← deformCircle_cos_angle, ← Real.cos_abs θ]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) deformCircleAngle_lt_pi.le
    exact abs_le.mpr hθ
  rw [deformCircle_re]
  nlinarith only [deformCircleRadius_sq,
    mul_le_mul_of_nonneg_left hcos deformCircleRadius_pos.le]

theorem deformCircle_near_norm {θ : ℝ}
    (hθ : θ ∈ Icc deformCircleAngle (2 * Real.pi - deformCircleAngle)) :
    ‖circleMap 1 deformCircleRadius θ‖ ≤ 1 / 2 := by
  have ha : |θ - Real.pi| ≤ Real.pi / 6 := by
    rw [abs_le]
    have hlo := hθ.1
    have hhi := hθ.2
    unfold deformCircleAngle at hlo hhi
    constructor <;> linarith only [hlo, hhi]
  have hc : deformCircleRadius ≤ Real.cos (θ - Real.pi) := by
    rw [deformCircleRadius, ← Real.cos_pi_div_six, ← Real.cos_abs (θ - Real.pi)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ha
  have hc' : Real.cos θ ≤ -deformCircleRadius := by
    rw [Real.cos_sub_pi] at hc
    linarith only [hc]
  have hsq := deformCircle_norm_sq θ
  have hm := mul_le_mul_of_nonneg_left hc' deformCircleRadius_pos.le
  nlinarith only [hsq, hm, deformCircleRadius_sq, norm_nonneg (circleMap 1 deformCircleRadius θ)]

theorem deformCircle_endpoint_top :
    circleMap 1 deformCircleRadius deformCircleAngle = airyRay (1 / 2) := by
  apply Complex.ext
  · rw [deformCircle_re, deformCircle_cos_angle]
    simp only [airyRay, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    nlinarith only [deformCircleRadius_sq]
  · simp [circleMap, airyRay, Complex.exp_im, deformCircle_sin_angle, deformCircleRadius]

theorem deformCircle_endpoint_bottom :
    circleMap 1 deformCircleRadius (-deformCircleAngle) = airyRay (-1 / 2) := by
  apply Complex.ext
  · rw [deformCircle_re, Real.cos_neg, deformCircle_cos_angle]
    simp only [airyRay, abs_of_nonpos (by norm_num : (-1 : ℝ) / 2 ≤ 0), Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    nlinarith only [deformCircleRadius_sq]
  · simp [circleMap, airyRay, Complex.exp_im, Real.sin_neg, deformCircle_sin_angle,
      deformCircleRadius, mul_neg, neg_mul]
    ring

end KPZDirectedLandscape.KPZFixedPoint
