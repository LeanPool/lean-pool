/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 117 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`990000\` through \`1000000\`. -/
def gs117 : List (ℕ × ℕ × ℕ) := [(149, 13805610713, 13805610718), (149, 0, 0), (149, 0, 0), (149, 0,
  0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0),
  (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149,
  0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0),
  (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149,
  0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0),
  (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149,
  0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0),
  (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (149,
  0, 0), (149, 0, 0), (149, 0, 0), (149, 0, 0), (17, 0, 0)]

theorem chunk117 : resEq (outer 1 1 23662 10000 990000 988514272897214 988538978330558 1095517718639
  1095517719814 13805459436 13805461008 gs117) 1000000 998471582592719 998496396556575 1102422469406
  1102422470586 13815509781 13815511333 = true := by
  decide +kernel

theorem sum117 : 990000 + (gs117.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
