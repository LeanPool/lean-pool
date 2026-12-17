/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/-
Adapted from gpartin/LeanMetricDerivation at commit
8b01b216ff3f9ea58f01e04bce61d60f05f3f103.
The upstream source is licensed under the MIT License and is used here under
the permission granted by that license.
-/

module

public import LeanPool.LatticeDiracDerivation.Metric.Frozen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-! # Compatibility tests at the vacuum matter gap -/

@[expose] public section
namespace LeanMetric

theorem gapAngleBound : (Real.pi / 3) * Real.cos (Real.pi / 3) < Real.sin (Real.pi / 3) := by
    rw [Real.cos_pi_div_three,Real.sin_pi_div_three]
    have hs : (4:ℝ)/3 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg (3:ℝ)]
    linarith [Real.pi_lt_four]

/-- Coefficient test at the vacuum matter gap. The hypotheses respectively
match the leading light speed, the matter gap, and the first dispersive
coefficient of the matter response. The last equation is multiplied by
sin γ to avoid dividing by the gap slope. -/
theorem gapMismatch (h l : ℝ) (light : h + l = 0)
    (gap : l * (Real.pi / 3) * Real.sin (Real.pi / 3) = 1) :
    2 * Real.sin (Real.pi / 3) ≠
      2 * h * Real.sin (Real.pi / 3) +
        l * (Real.sin (Real.pi / 3) + (Real.pi / 3) * Real.cos (Real.pi / 3)) := by
  have pos : 0 < Real.sin (Real.pi/3) := by
    rw [Real.sin_pi_div_three]
    positivity
  have hl : 0 < l := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hn (show 0 ≤ Real.pi/3 by positivity)) pos.le
    linarith
  have bound := gapAngleBound
  intro eq
  rw [show h = -l by linarith] at eq
  nlinarith [mul_lt_mul_of_pos_left bound hl]

end LeanMetric
