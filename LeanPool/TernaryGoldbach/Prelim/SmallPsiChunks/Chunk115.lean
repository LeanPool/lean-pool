/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 115 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`970000\` through \`980000\`. -/
def gs115 : List (ℕ × ℕ × ℕ) := [(147, 13785202883, 13785202888), (147, 0, 0), (147, 0, 0), (147, 0,
  0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0),
  (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147,
  0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (147, 0, 0), (148, 0, 0), (148, 0, 0),
  (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148,
  0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0),
  (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148,
  0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0),
  (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (148,
  0, 0), (148, 0, 0), (148, 0, 0), (148, 0, 0), (108, 0, 0)]

theorem chunk115 : resEq (outer 1 1 23662 10000 970000 968828629243099 968853118918236 1088619004107
  1088619005277 13785050536 13785052164 gs115) 980000 978716043523562 978740642097793 1088619004107
  1088619005277 13795307051 13795308648 = true := by
  decide +kernel

theorem sum115 : 970000 + (gs115.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
