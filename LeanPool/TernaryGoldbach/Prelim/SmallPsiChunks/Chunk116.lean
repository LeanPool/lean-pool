/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 116 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from `980000` through `990000`. -/
def gs116 : List (ℕ × ℕ × ℕ) := [(148, 13795458857, 13795458862), (148, 0, 0), (148, 0, 0), (148, 0,
  0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0),
  (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148,
  0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0),
  (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148,
  0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0),
  (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (149, 0, 0), (149, 0, 0), (149,
  0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0),
  (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149,
  0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (63, 0, 0)]

theorem chunk116 : resEq (outer 1 1 23662 10000 980000 978716043523562 978740642097793 1088619004107
  1088619005277 13795307051 13795308648 gs116) 990000 988514272897214 988538978330558 1095517718639
  1095517719814 13805459436 13805461008 = true := by
  decide +kernel

theorem sum116 : 980000 + (gs116.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
