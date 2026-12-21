/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.RightHit.GeometricTail

/-! The terminal crossing probability and the one-step memorylessness in MQR (2.20). -/

public section

namespace KPZDirectedLandscape.TASEP

/-- The singleton recursion is the total probability of landing strictly above the barrier. -/
theorem right_hit_hasSum_terminal (z b : ℤ) :
    HasSum (fun w : ℤ => if b < w then qPower 1 w z else 0) (rightFirstHitAtLast [b] z) := by
  let a := max b z
  let site (k : ℕ) : ℤ := a + ((k : ℤ) + 1)
  have hinj : Function.Injective site := by
    intro k l heq
    change a + ((k : ℤ) + 1) = a + ((l : ℤ) + 1) at heq
    omega
  have haz : z ≤ a := le_max_right _ _
  have hab : b ≤ a := le_max_left _ _
  have hmass : (2 : ℝ) ^ (z - a) = rightFirstHitAtLast [b] z := by
    rw [rightFirstHitAtLast]
    congr 1
    change z - max b z = min 0 (z - b)
    rcases le_total b z with h | h
    · rw [max_eq_right h, min_eq_left (by omega), sub_self]
    · rw [max_eq_left h, min_eq_right (by omega)]
  rw [← hmass]
  refine (hinj.hasSum_iff ?_).mp ((right_hit_hasSum_geometric_tail haz).congr_fun ?_)
  · intro w hw
    by_cases hbw : b < w
    · rw [ite_eq_left hbw, qPower_one, ite_eq_right]
      intro hzw
      apply hw
      have haw : a < w := max_lt_iff.mpr ⟨hbw, hzw⟩
      refine ⟨(w - a - 1).toNat, ?_⟩
      change a + (((w - a - 1).toNat : ℤ) + 1) = w
      rw [Int.toNat_of_nonneg (by omega)]
      omega
    · rw [ite_eq_right hbw]
  · intro k
    have hk : b < site k := by
      dsimp [site]
      omega
    exact ite_eq_left hk

/-- Given a strict crossing from below, the weight of the landing site depends only on the overshoot. -/
theorem right_overshoot_factor {z b w : ℤ} (hz : z ≤ b) (hw : b < w) :
    qPower 1 w z = (2 : ℝ) ^ (b - w) * rightFirstHitAtLast [b] z := by
  rw [qPower_one, ite_eq_left (hz.trans_lt hw), rightFirstHitAtLast, min_eq_right (by omega),
    ← zpow_add₀ (show (2 : ℝ) ≠ 0 by norm_num)]
  congr 1
  omega

end KPZDirectedLandscape.TASEP
