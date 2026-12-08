/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 93 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`750000\` through \`760000\`. -/
def gs93 : List (ℕ × ℕ × ℕ) := [(129, 13528000468, 13528000473), (129, 0, 0), (129, 0, 0), (129, 0,
  0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (130, 0, 0), (130, 0, 0),
  (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130,
  0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0),
  (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130,
  0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0),
  (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130,
  0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0),
  (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130,
  0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0),
  (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (129, 0, 0)]

theorem chunk93 : resEq (outer 1 1 23662 10000 750000 748720198731459 748742075365838 969323419656
  969323420731 13527827305 13527829673 gs93) 760000 758735628006145 758757632802281 969323419656
  969323420731 13541072548 13541074878 = true := by
  decide +kernel

theorem sum93 : 750000 + (gs93.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
