/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 114 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`960000\` through \`970000\`. -/
def gs114 : List (ℕ × ℕ × ℕ) := [(146, 13774840633, 13774840638), (146, 0, 0), (146, 0, 0), (147, 0,
  0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0),
  (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147,
  0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0),
  (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147,
  0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0),
  (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147,
  0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0),
  (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147,
  0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (7, 0, 0)]

theorem chunk114 : resEq (outer 1 1 23662 10000 960000 958741851658025 958766229255803 1081728394989
  1081728396154 13774687740 13774689384 gs114) 970000 968828629243099 968853118918236 1088619004107
  1088619005277 13785050536 13785052164 = true := by
  decide +kernel

theorem sum114 : 960000 + (gs114.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
