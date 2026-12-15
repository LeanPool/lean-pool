/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 0 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from `1` through `12`. -/
def gs0 : List (ℕ × ℕ × ℕ) := [(1, 693147178, 693147183), (1, 1098612286, 1098612291), (1,
  1386294359, 1386294364), (1, 1609437910, 1609437915), (1, 1791759467, 1791759472), (1, 1945910147,
  1945910152), (1, 2079441539, 2079441544), (1, 2197224575, 2197224580), (1, 2302585090,
  2302585095), (1, 2397895270, 2397895275), (1, 2484906647, 2484906652)]

theorem chunk0 : resEq (outer 1000000 1 1000000 1 1 0 0 0 0 0 0 gs0) 12 7745002791 7745002816
  2484906642 2484906657 2484906647 2484906652 = true := by
  decide +kernel

theorem sum0 : 1 + (gs0.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
