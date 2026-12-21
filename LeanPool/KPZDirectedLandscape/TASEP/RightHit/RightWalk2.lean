/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk

import Mathlib.Algebra.BigOperators.Field

/-! Removing the geometric weight from the first-step recursion. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

/-- The kernel's geometric weight telescopes across a surviving first step. -/
theorem right_hit_normalized_cons (b c : ℤ) (bs : List ℤ) (z : ℤ) :
    rightFirstHitAtLast (b :: c :: bs) z / (2 : ℝ) ^ z =
      ∑ w ∈ Finset.Ioc z b, rightFirstHitAtLast (c :: bs) w / (2 : ℝ) ^ w := by
  rw [rightFirstHitAtLast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro w hw
  rw [qPower_one, ite_eq_left (Finset.mem_Ioc.mp hw).1,
    zpow_sub₀ (show (2 : ℝ) ≠ 0 by norm_num)]
  have hnz : (2 : ℝ) ^ z ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [div_mul_eq_mul_div, div_div, mul_comm ((2 : ℝ) ^ w)]
  exact mul_div_mul_left _ _ hnz

end KPZDirectedLandscape.TASEP
