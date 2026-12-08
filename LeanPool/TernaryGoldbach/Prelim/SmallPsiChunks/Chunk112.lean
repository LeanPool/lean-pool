/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 112 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`940000\` through \`950000\`. -/
def gs112 : List (ℕ × ℕ × ℕ) := [(145, 13753789395, 13753789400), (145, 0, 0), (145, 0, 0), (145, 0,
  0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0),
  (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145,
  0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0),
  (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145,
  0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0),
  (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145,
  0, 0), (145, 0, 0), (145, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0),
  (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146,
  0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (146, 0, 0), (123, 0, 0)]

theorem chunk112 : resEq (outer 1 1 23662 10000 940000 939045537483162 939069695163117 1067965581873
  1067965583028 13753634301 13753636001 gs112) 950000 948951855822348 948976124441292 1074843908339
  1074843909499 13764216426 13764218098 = true := by
  decide +kernel

theorem sum112 : 940000 + (gs112.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
