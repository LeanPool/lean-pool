/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.QPower.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Newton.Pascal

/-! Agreement and Pascal recurrence for the extended kernel in MQR (2.23)–(2.24). -/

public section

namespace KPZDirectedLandscape.TASEP

theorem qBar_eq_qPower (n : ℕ+) {x y : ℤ} (h : y < x) :
    qBar n x y = qPower n.val x y := by
  have hn : n.val ≠ 0 := Nat.ne_of_gt n.property
  by_cases hd : (n.val : ℤ) ≤ x - y
  · simp only [qBar, qPower, ite_eq_right hn, ite_eq_left hd]
  · have hd₀ : 0 ≤ x - y - 1 := by omega
    have hcast : ((x - y - 1).toNat : ℤ) = x - y - 1 := Int.toNat_of_nonneg hd₀
    have hlt : (x - y - 1).toNat < n.val - 1 := by omega
    have hchoose : polyChoose (x - y - 1) (n.val - 1) = 0 := by
      rw [← hcast, polyChoose_natCast, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
    simp only [qBar, hchoose, mul_zero, qPower, ite_eq_right hn, ite_eq_right hd]

theorem qBar_succ_sub (n : ℕ+) (x y : ℤ) :
    2 * qBar (n + 1) (x + 1) y - qBar (n + 1) x y = qBar n x y := by
  have hn : (n + 1).val - 1 = (n.val - 1) + 1 := by
    change n.val + 1 - 1 = (n.val - 1) + 1
    exact (Nat.add_sub_cancel n.val 1).trans (Nat.sub_add_cancel n.property).symm
  have hscale : 2 * (2 : ℝ) ^ (y - (x + 1)) = 2 ^ (y - x) := by
    conv_lhs =>
      lhs
      rw [← zpow_one (2 : ℝ)]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  simp only [qBar, hn, ← mul_assoc, hscale,
    show x + 1 - y - 1 = (x - y - 1) + 1 by omega, polyChoose_pascal]
  ring

end KPZDirectedLandscape.TASEP
