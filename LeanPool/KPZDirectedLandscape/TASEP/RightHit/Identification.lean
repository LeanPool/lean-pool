/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.RightWalk
public import LeanPool.KPZDirectedLandscape.TASEP.Boundary.Degree
import LeanPool.KPZDirectedLandscape.TASEP.RightHit.Backward2

/-! Identify the first-hit recursion for any strictly increasing barrier list. -/

public section

namespace KPZDirectedLandscape.TASEP

/-- The normalized terminal mass and each preterminal row agree with the boundary polynomial
on the half-line below the first barrier. -/
theorem right_hit_boundary_of_list (centers : List ℤ) (last : ℤ)
    (horder : (centers ++ [last]).Pairwise (· < ·)) :
    ∀ z ≤ (centers ++ [last]).headD last,
      rightFirstHitAtLast (centers ++ [last]) z = (2 : ℝ) ^ z * boundaryPolynomial centers last z
        := by
  suffices hnormalized : ∀ z ≤ (centers ++ [last]).headD last,
      rightFirstHitAtLast (centers ++ [last]) z / (2 : ℝ) ^ z =
        boundaryPolynomial centers last z by
    intro z hz
    have hnz : (2 : ℝ) ^ z ≠ 0 := zpow_ne_zero _ (by norm_num)
    exact (div_eq_iff hnz).mp (hnormalized z hz) |>.trans (mul_comm _ _)
  induction centers with
  | nil =>
    intro z hz
    change z ≤ last at hz
    change rightFirstHitAtLast [last] z / (2 : ℝ) ^ z = (2 : ℝ) ^ (-last)
    rw [rightFirstHitAtLast, min_eq_right (by omega), ← zpow_sub₀ (by norm_num)]
    congr 1
    omega
  | cons b centers ih =>
    change (b :: (centers ++ [last])).Pairwise (· < ·) at horder
    obtain ⟨hbelow, htail⟩ := List.pairwise_cons.mp horder
    have hnext := ih htail
    cases centers with
    | nil =>
      apply right_hit_normalized_row b last last [] []
      intro w hw
      exact hnext w (hw.trans (hbelow last (by simp)).le)
    | cons c cs =>
      apply right_hit_normalized_row b c last (cs ++ [last]) (c :: cs)
      intro w hw
      exact hnext w (hw.trans (hbelow c (by simp)).le)

end KPZDirectedLandscape.TASEP
