/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 113 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`950000\` through \`960000\`. -/
def gs113 : List (ℕ × ℕ × ℕ) := [(146, 13764370933, 13764370938), (146, 0, 0), (146, 0, 0), (146, 0,
  0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0),
  (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146,
  0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0),
  (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146,
  0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0),
  (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146,
  0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0),
  (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146,
  0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (72, 0, 0)]

theorem chunk113 : resEq (outer 1 1 23662 10000 950000 948951855822348 948976124441292 1074843908339
  1074843909499 13764216426 13764218098 gs113) 960000 958741851658025 958766229255803 1081728394989
  1081728396154 13774687740 13774689384 = true := by
  decide +kernel

theorem sum113 : 950000 + (gs113.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
