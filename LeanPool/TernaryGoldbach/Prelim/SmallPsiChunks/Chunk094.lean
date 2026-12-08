/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 94 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`760000\` through \`770000\`. -/
def gs94 : List (ℕ × ℕ × ℕ) := [(130, 13541244748, 13541244753), (130, 0, 0), (130, 0, 0), (130, 0,
  0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0),
  (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130, 0, 0), (130,
  0, 0), (130, 0, 0), (130, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0),
  (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131,
  0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0),
  (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131,
  0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0),
  (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131,
  0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0),
  (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (131, 0, 0), (65, 0, 0)]

theorem chunk94 : resEq (outer 1 1 23662 10000 760000 758735628006145 758757632802281 969323419656
  969323420731 13541072548 13541074878 gs94) 770000 768963989167771 768986123250138 976099926646
  976099927726 13554144658 13554146936 = true := by
  decide +kernel

theorem sum94 : 760000 + (gs94.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
