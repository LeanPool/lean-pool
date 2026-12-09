/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 95 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from `770000` through `780000`. -/
def gs95 : List (ℕ × ℕ × ℕ) := [(131, 13554315907, 13554315912), (131, 0, 0), (131, 0, 0), (131, 0,
  0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0),
  (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131,
  0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0),
  (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131,
  0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0),
  (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132,
  0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0),
  (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132,
  0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0),
  (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (132, 0, 0), (2, 0, 0)]

theorem chunk95 : resEq (outer 1 1 23662 10000 770000 768963989167771 768986123250138 976099926646
  976099927726 13554144658 13554146936 gs95) 780000 778930969020513 778953228695428 989664309467
  989664310557 13567048079 13567050320 = true := by
  decide +kernel

theorem sum95 : 770000 + (gs95.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
