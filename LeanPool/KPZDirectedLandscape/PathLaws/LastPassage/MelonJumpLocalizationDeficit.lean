/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Melon jump localization deficit -/

@[expose] public section

/-! The corrected scalar jump-localization deficit in DOV L:zk-unif-bound. -/

namespace PathLaws.DL

/-- DOV L:zk-unif-bound (E:with-part), corrected mesh coefficient estimate.
For an inner mesh pair, the rounded coefficient `2√2 - 2l - 1/r` has deficit
at least `η²/2`, using the exact rounding allowance `18δ` and
`δ ≤ η²/36`. -/
theorem rounded_jump_deficit
    {a l r δ η : ℝ}
    (ha₀ : 1 / 4 ≤ a) (ha₁ : a ≤ 2) (hl : l ≤ a) (hr : a ≤ r)
    (hlδ : a - l ≤ δ) (hrδ : r - a ≤ δ)
    (hη : 0 ≤ η) (hδ : δ ≤ η ^ 2 / 36)
    (hfar : η ≤ |a - Real.sqrt 2 / 2|) :
    2 * Real.sqrt 2 - 2 * l - 1 / r ≤ -(η ^ 2) / 2 :=
by
  have ha : 0 < a := by linarith
  have hrpos : 0 < r := lt_of_lt_of_le ha hr
  have hδ₀ : 0 ≤ δ := by linarith
  have hsq : Real.sqrt 2 ^ 2 = 2 :=
    Real.sq_sqrt (by norm_num)
  have hsquare : η ^ 2 ≤ (a - Real.sqrt 2 / 2) ^ 2 := by
    -- Square the far-from-peak condition.
    have h := mul_self_le_mul_self hη hfar
    nlinarith [sq_abs (a - Real.sqrt 2 / 2)]
  have hcoef : 1 ≤ 2 / a := by
    apply (le_div_iff₀ ha).2
    linarith
  have hprod : η ^ 2 ≤ (2 / a) * (a - Real.sqrt 2 / 2) ^ 2 := by
    -- Since `a ≤ 2`, the quadratic coefficient is at least one.
    have haux : 0 ≤ (2 / a - 1) * (a - Real.sqrt 2 / 2) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    nlinarith
  have hid :
      2 * Real.sqrt 2 - 2 * a - 1 / a =
        -(2 / a) * (a - Real.sqrt 2 / 2) ^ 2 := by
    -- Rewrite the centered quadratic exactly.
    field_simp [ne_of_gt ha]
    nlinarith
  have hbase : 2 * Real.sqrt 2 - 2 * a - 1 / a ≤ -η ^ 2 := by
    -- The unrounded coefficient inherits the quadratic deficit.
    rw [hid]
    linarith
  have har : 1 / 16 ≤ a * r := by
    -- The lower endpoint `1/4` of the inner interval controls the denominator.
    calc
      1 / 16 = (1 / 4 : ℝ) * (1 / 4) := by norm_num
      _ ≤ a * r :=
        mul_le_mul ha₀ (ha₀.trans hr) (by norm_num) ha.le
  have hden : 0 < a * r := mul_pos ha hrpos
  have hfrac : (r - a) / (a * r) ≤ 16 * δ := by
    -- Bound the reciprocal perturbation using `r-a ≤ δ`.
    apply (div_le_iff₀ hden).2
    have h16 : 1 ≤ 16 * (a * r) := by nlinarith
    have haux : 0 ≤ δ * (16 * (a * r) - 1) :=
      mul_nonneg hδ₀ (by linarith)
    nlinarith
  have hrecip : 1 / a - 1 / r ≤ 16 * δ := by
    -- Express the reciprocal difference over the common denominator.
    have heq : 1 / a - 1 / r = (r - a) / (a * r) := by
      field_simp [ne_of_gt ha, ne_of_gt hrpos]
    rw [heq]
    exact hfrac
  -- Rounding the linear and reciprocal terms costs at most 2δ and 16δ.
  -- The mesh bound leaves at least half the original square deficit.
  have h18 : 18 * δ ≤ η ^ 2 / 2 := by linarith
  linarith

/-- DL-ERRATA §2, outer-region mesh deficit: the exterior coefficient is
strictly below `-1`. This scalar estimate is used by the independent finite
mesh argument. -/
theorem outer_region_deficit : 2 * Real.sqrt 2 - 4 < -1 := by
  have hsqrt : Real.sqrt 2 < 3 / 2 := Real.sqrt_two_lt_three_halves
  linarith

end PathLaws.DL
