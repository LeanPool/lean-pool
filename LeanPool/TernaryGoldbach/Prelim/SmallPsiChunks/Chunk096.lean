/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 96 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`780000\` through \`790000\`. -/
def gs96 : List (ℕ × ℕ × ℕ) := [(132, 13567218413, 13567218418), (132, 0, 0), (132, 0, 0), (132, 0,
  0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0),
  (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132,
  0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0),
  (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132,
  0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0),
  (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (133, 0, 0), (133,
  0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0),
  (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133,
  0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0),
  (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (72, 0, 0)]

theorem chunk96 : resEq (outer 1 1 23662 10000 780000 778930969020513 778953228695428 989664309467
  989664310557 13567048079 13567050320 gs96) 790000 788948078303475 788970462776110 996452154447
  996452155542 13579787129 13579789322 = true := by
  decide +kernel

theorem sum96 : 780000 + (gs96.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
