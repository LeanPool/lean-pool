/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 20 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`47728\` through \`50000\`. -/
def gs20 : List (ℕ × ℕ × ℕ) := [(32, 10773943746, 10773943751), (32, 0, 0), (32, 0, 0), (32, 0, 0),
  (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0),
  (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0), (32, 0, 0),
  (32, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0),
  (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0),
  (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0),
  (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0),
  (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0),
  (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0), (33, 0, 0),
  (33, 0, 0), (16, 0, 0)]

theorem chunk20 : resEq (outer 1 1 23662 10000 47728 47429150187344 47435118276747 248532164494
  248532164909 10773211229 10773335826 gs20) 50000 49728862457905 49734975638883 253939336263
  253939336683 10819762966 10819793608 = true := by
  decide +kernel

theorem sum20 : 47728 + (gs20.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
