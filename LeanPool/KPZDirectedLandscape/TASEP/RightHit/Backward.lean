/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk
import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk2

/-! The normalized right-walk recursion has a zero at the barrier and a backward
difference given by the next row. Both statements include equality at the barrier. -/

public section

open scoped BigOperators

namespace KPZDirectedLandscape.TASEP

theorem right_hit_preterminal_anchor (b c : ℤ) (bs : List ℤ) :
    rightFirstHitAtLast (b :: c :: bs) b = 0 := by
  rw [rightFirstHitAtLast, Finset.Ioc_self, Finset.sum_empty]

theorem right_hit_normalized_sub (b c : ℤ) (bs : List ℤ) {z : ℤ} (hz : z ≤ b) :
    rightFirstHitAtLast (b :: c :: bs) (z - 1) / (2 : ℝ) ^ (z - 1) -
      rightFirstHitAtLast (b :: c :: bs) z / (2 : ℝ) ^ z =
        rightFirstHitAtLast (c :: bs) z / (2 : ℝ) ^ z := by
  have hinterval : Finset.Ioc (z - 1) b = insert z (Finset.Ioc z b) := by
    ext w
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [right_hit_normalized_cons, right_hit_normalized_cons, hinterval,
    Finset.sum_insert Finset.left_notMem_Ioc, add_sub_cancel_right]

end KPZDirectedLandscape.TASEP
