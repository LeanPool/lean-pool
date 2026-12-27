/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

/- Ported from PaperLib, release v4.36.0.
https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Probability/SteinMethod/NormalEquation/Indicator.lean
-/

public import LeanPool.GaussianFourthMoment.MillsRatio
public import LeanPool.GaussianFourthMoment.SteinEquation

import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# The normal Stein equation for the indicator of a half-line

This file studies the canonical solution of the normal Stein equation for the test function
`(Set.Iic z).indicator 1`. It expresses the solution with Mills' ratio, defines a version of its
derivative for which the Stein equation holds at every real point, including `z`, and bounds this
derivative by `1` in absolute value.

## Main declarations

* `ProbabilityTheory.steinIndicatorSol`, `ProbabilityTheory.steinIndicatorDeriv`: the solution and
  the version of its derivative.
* `ProbabilityTheory.steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio`,
  `ProbabilityTheory.steinIndicatorSol_eq_cdf_mul_millsRatio`: formulas with Mills' ratio for
  `w ≤ z` and for `z ≤ w`.
* `ProbabilityTheory.steinIndicatorDeriv_sub_mul_steinIndicatorSol`: the Stein equation at every
  real point.
* `ProbabilityTheory.steinIndicatorDeriv_pos_of_le`,
  `ProbabilityTheory.steinIndicatorDeriv_neg_of_gt`: the sign of the derivative.
* `ProbabilityTheory.abs_steinIndicatorDeriv_lt_one`,
  `ProbabilityTheory.abs_steinIndicatorDeriv_le_one`: the uniform bound.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Indicator Stein Solution and Mills-Ratio Representations -/

section IndicatorSolution

/-- The canonical normal Stein solution associated with the half-line indicator
`(Set.Iic z).indicator (1 : ℝ → ℝ)`. -/
def steinIndicatorSol (z : ℝ) : ℝ → ℝ :=
  normalSteinSol ((Set.Iic z).indicator (1 : ℝ → ℝ))

/-- Pointwise evaluation of `steinIndicatorSol z` at `w : ℝ`. -/
@[simp, grind =]
theorem steinIndicatorSol_apply (z w : ℝ) :
    steinIndicatorSol z w = normalSteinSol ((Set.Iic z).indicator (1 : ℝ → ℝ)) w := rfl

private lemma gaussianPDFReal_zero_one_ne_zero (w : ℝ) : gaussianPDFReal 0 1 w ≠ 0 :=
  (gaussianPDFReal_pos 0 1 w one_ne_zero).ne'

/-- Every half-line indicator `(Set.Iic z).indicator 1` is integrable under `gaussianReal 0 1`. -/
theorem integrable_indicator_Iic_one_gaussianReal (z : ℝ) :
    Integrable ((Set.Iic z).indicator (1 : ℝ → ℝ)) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).indicator measurableSet_Iic

/-- The standard-normal integral of `(Set.Iic z).indicator 1` equals the standard Gaussian
cumulative distribution function `cdf (gaussianReal 0 1) z`. -/
theorem integral_indicator_Iic_one_gaussianReal (z : ℝ) :
    ∫ u, (Set.Iic z).indicator (1 : ℝ → ℝ) u ∂gaussianReal 0 1 = cdf (gaussianReal 0 1) z := by
  rw [integral_indicator measurableSet_Iic, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
    cdf_eq_real]

private lemma setIntegral_Iic_gaussianPDFReal_eq_cdf (w : ℝ) :
    ∫ u in Iic w, gaussianPDFReal 0 1 u = cdf (gaussianReal 0 1) w := by
  rw [TauCeti.Probability.integral_Iic_gaussianPDFReal 0 one_ne_zero w,
    TauCeti.Probability.cdf_gaussianReal_zero_one w]; simp

/-- Closed-form Mills-ratio formula for `steinIndicatorSol z w` when `w ≤ z`. -/
theorem steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorSol z w = (1 - cdf (gaussianReal 0 1) z) * millsRatio (-w) := by
  rw [steinIndicatorSol_apply, normalSteinSol_eq_inv_gaussianPDFReal_mul_integral,
    integral_indicator_Iic_one_gaussianReal]
  have hcongr : ∫ u in Iic w, ((Set.Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) *
      gaussianPDFReal 0 1 u =
      ∫ u in Iic w, (1 - cdf (gaussianReal 0 1) z) * gaussianPDFReal 0 1 u := by
    refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
    rw [indicator_of_mem (mem_Iic.mpr ((mem_Iic.mp hu).trans hw)), Pi.one_apply]
  rw [hcongr, integral_const_mul, setIntegral_Iic_gaussianPDFReal_eq_cdf,
    millsRatio_def, gaussianQ_eq_cdf_neg, neg_neg, TauCeti.Probability.gaussianPDFReal_zero_neg]
  field_simp [gaussianPDFReal_zero_one_ne_zero w]

/-- Closed-form Mills-ratio formula for `steinIndicatorSol z w` when `z ≤ w`. -/
theorem steinIndicatorSol_eq_cdf_mul_millsRatio {z w : ℝ} (hw : z ≤ w) :
    steinIndicatorSol z w = cdf (gaussianReal 0 1) z * millsRatio w := by
  rw [steinIndicatorSol_apply, normalSteinSol_eq_inv_gaussianPDFReal_mul_integral,
    setIntegral_Iic_sub_integral_gaussianPDFReal_eq_neg_Ioi
      (integrable_indicator_Iic_one_gaussianReal z),
    integral_indicator_Iic_one_gaussianReal]
  have hcongr : ∫ u in Ioi w, ((Set.Iic z).indicator (1 : ℝ → ℝ) u - cdf (gaussianReal 0 1) z) *
      gaussianPDFReal 0 1 u =
      ∫ u in Ioi w, (-cdf (gaussianReal 0 1) z) * gaussianPDFReal 0 1 u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hnot : u ∉ Iic z := by simp only [mem_Iic, not_le]; exact hw.trans_lt (mem_Ioi.mp hu)
    rw [indicator_of_notMem hnot, zero_sub]
  rw [hcongr, integral_const_mul, ← gaussianQ_eq_integral_gaussianPDFReal, millsRatio_def]
  field_simp [gaussianPDFReal_zero_one_ne_zero w]

end IndicatorSolution

/-! ### 2. Derivative and Stein Equation -/

section IndicatorDerivative

/-- The canonical left-continuous Stein derivative multiplier `steinIndicatorDeriv z w`
associated with `steinIndicatorSol z`. It satisfies `steinIndicatorDeriv z w - w *
steinIndicatorSol z w = (Set.Iic z).indicator 1 w - Φ(z)` everywhere, and agrees with
`deriv (steinIndicatorSol z) w` for all `w ≠ z`. -/
def steinIndicatorDeriv (z w : ℝ) : ℝ :=
  if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
  else cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)

/-- Pointwise evaluation of `steinIndicatorDeriv z w`. -/
@[simp, grind =]
theorem steinIndicatorDeriv_apply (z w : ℝ) :
    steinIndicatorDeriv z w =
      if w ≤ z then (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))
      else cdf (gaussianReal 0 1) z * (w * millsRatio w - 1) := rfl

/-- Evaluation of `steinIndicatorDeriv z w` when `w ≤ z`. -/
theorem steinIndicatorDeriv_of_le {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorDeriv z w = (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w)) := by
  simp [steinIndicatorDeriv, hw]

/-- Evaluation of `steinIndicatorDeriv z w` when `z < w`. -/
theorem steinIndicatorDeriv_of_gt {z w : ℝ} (hw : z < w) :
    steinIndicatorDeriv z w = cdf (gaussianReal 0 1) z * (w * millsRatio w - 1) := by
  simp [steinIndicatorDeriv, not_le.mpr hw]

/-- Exact pointwise Stein ODE satisfied everywhere on `ℝ` (including at `w = z`) by
`(steinIndicatorSol z, steinIndicatorDeriv z)`. -/
theorem steinIndicatorDeriv_sub_mul_steinIndicatorSol (z w : ℝ) :
    steinIndicatorDeriv z w - w * steinIndicatorSol z w =
      (Set.Iic z).indicator (1 : ℝ → ℝ) w - cdf (gaussianReal 0 1) z := by
  by_cases hw : w ≤ z
  · rw [steinIndicatorDeriv_of_le hw, steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio hw,
      indicator_of_mem (mem_Iic.mpr hw), Pi.one_apply]
    ring
  · have hlt : z < w := lt_of_not_ge hw
    rw [steinIndicatorDeriv_of_gt hlt, steinIndicatorSol_eq_cdf_mul_millsRatio hlt.le,
      indicator_of_notMem (by simp [hw]), zero_sub]
    ring

/-- `steinIndicatorDeriv z` is measurable for every `z : ℝ`. -/
@[fun_prop]
theorem measurable_steinIndicatorDeriv (z : ℝ) : Measurable (steinIndicatorDeriv z) := by
  have hm1 : Measurable (fun w ↦ (1 - cdf (gaussianReal 0 1) z) * (1 + w * millsRatio (-w))) :=
    measurable_const.mul (measurable_const.add
      (measurable_id.mul (continuous_millsRatio.measurable.comp measurable_neg)))
  have hm2 : Measurable (fun w ↦ cdf (gaussianReal 0 1) z * (w * millsRatio w - 1)) :=
    measurable_const.mul ((measurable_id.mul continuous_millsRatio.measurable).sub measurable_const)
  rw [show steinIndicatorDeriv z = _ from funext (steinIndicatorDeriv_apply z)]
  exact hm1.ite measurableSet_Iic hm2

end IndicatorDerivative

/-! ### 3. Sign and Uniform Bound of the Derivative -/

section IndicatorBounds

private lemma one_sub_cdf_mul_one_add_mul_millsRatio_self (w : ℝ) :
    (1 - cdf (gaussianReal 0 1) w) * (1 + w * millsRatio (-w)) =
      1 - cdf (gaussianReal 0 1) w * (1 - w * millsRatio w) := by
  have hcross : (1 - cdf (gaussianReal 0 1) w) * millsRatio (-w) =
      cdf (gaussianReal 0 1) w * millsRatio w := by
    rw [← steinIndicatorSol_eq_one_sub_cdf_mul_millsRatio le_rfl,
      steinIndicatorSol_eq_cdf_mul_millsRatio le_rfl]
  linear_combination w * hcross

/-- For `w ≤ z`, `steinIndicatorDeriv z w` is strictly positive. -/
theorem steinIndicatorDeriv_pos_of_le {z w : ℝ} (hw : w ≤ z) : 0 < steinIndicatorDeriv z w := by
  rw [steinIndicatorDeriv_of_le hw]
  exact mul_pos (sub_pos.mpr (TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z))
    (by linarith [mul_millsRatio_lt_one (-w)])

/-- For `z < w`, `steinIndicatorDeriv z w` is strictly negative. -/
theorem steinIndicatorDeriv_neg_of_gt {z w : ℝ} (hw : z < w) : steinIndicatorDeriv z w < 0 := by
  rw [steinIndicatorDeriv_of_gt hw]
  exact mul_neg_of_pos_of_neg (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z)
    (sub_neg.mpr (mul_millsRatio_lt_one w))

/-- For `w ≤ z`, `steinIndicatorDeriv z w < 1`. -/
theorem steinIndicatorDeriv_lt_one_of_le {z w : ℝ} (hw : w ≤ z) :
    steinIndicatorDeriv z w < 1 := by
  rw [steinIndicatorDeriv_of_le hw]
  have h1 : 1 - cdf (gaussianReal 0 1) z ≤ 1 - cdf (gaussianReal 0 1) w :=
    sub_le_sub_left
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hw) 1
  have hpos : 0 < 1 + w * millsRatio (-w) := by linarith [mul_millsRatio_lt_one (-w)]
  refine (mul_le_mul_of_nonneg_right h1 hpos.le).trans_lt ?_
  rw [one_sub_cdf_mul_one_add_mul_millsRatio_self]
  have hp : 0 < cdf (gaussianReal 0 1) w * (1 - w * millsRatio w) :=
    mul_pos (TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero w)
      (sub_pos.mpr (mul_millsRatio_lt_one w))
  linarith

/-- For `z < w`, `-1 < steinIndicatorDeriv z w`. -/
theorem neg_one_lt_steinIndicatorDeriv_of_gt {z w : ℝ} (hw : z < w) :
    -1 < steinIndicatorDeriv z w := by
  rw [← neg_lt_neg_iff, neg_neg, steinIndicatorDeriv_of_gt hw]
  have h1 : cdf (gaussianReal 0 1) z ≤ cdf (gaussianReal 0 1) w :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hw.le
  have hpos : 0 < 1 - w * millsRatio w := sub_pos.mpr (mul_millsRatio_lt_one w)
  calc -(cdf (gaussianReal 0 1) z * (w * millsRatio w - 1))
      = cdf (gaussianReal 0 1) z * (1 - w * millsRatio w) := by ring
    _ ≤ cdf (gaussianReal 0 1) w * (1 - w * millsRatio w) := mul_le_mul_of_nonneg_right h1 hpos.le
    _ = 1 - (1 - cdf (gaussianReal 0 1) w) * (1 + w * millsRatio (-w)) := by
        linarith [one_sub_cdf_mul_one_add_mul_millsRatio_self w]
    _ < 1 := by
        have hpos2 : 0 < (1 - cdf (gaussianReal 0 1) w) * (1 + w * millsRatio (-w)) := by
          rw [← steinIndicatorDeriv_of_le (le_rfl (a := w))]
          exact steinIndicatorDeriv_pos_of_le le_rfl
        linarith

/-- Strict uniform derivative bound `|steinIndicatorDeriv z w| < 1` for all `z, w : ℝ`. -/
theorem abs_steinIndicatorDeriv_lt_one (z w : ℝ) : |steinIndicatorDeriv z w| < 1 := by
  by_cases hw : w ≤ z
  · rw [abs_of_pos (steinIndicatorDeriv_pos_of_le hw)]
    exact steinIndicatorDeriv_lt_one_of_le hw
  · have hlt : z < w := lt_of_not_ge hw
    rw [abs_of_neg (steinIndicatorDeriv_neg_of_gt hlt)]
    linarith [neg_one_lt_steinIndicatorDeriv_of_gt hlt]

/-- Non-strict uniform derivative bound `|steinIndicatorDeriv z w| ≤ 1` for all `z, w : ℝ`. -/
theorem abs_steinIndicatorDeriv_le_one (z w : ℝ) : |steinIndicatorDeriv z w| ≤ 1 :=
  (abs_steinIndicatorDeriv_lt_one z w).le

end IndicatorBounds

end ProbabilityTheory

end
