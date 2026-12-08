/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 92 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`740000\` through \`750000\`. -/
def gs92 : List (ℕ × ℕ × ℕ) := [(129, 13514579772, 13514579777), (129, 0, 0), (129, 0, 0), (129, 0,
  0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0),
  (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129,
  0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0),
  (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129,
  0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0),
  (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129,
  0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0),
  (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129,
  0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0),
  (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (67, 0, 0)]

theorem chunk92 : resEq (outer 1 1 23662 10000 740000 739160766411705 739182520109709 962563004967
  962563006037 13514404254 13514406673 gs92) 750000 748720198731459 748742075365838 969323419656
  969323420731 13527827305 13527829673 = true := by
  decide +kernel

theorem sum92 : 740000 + (gs92.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
