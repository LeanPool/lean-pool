/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 102 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`840000\` through \`850000\`. -/
def gs102 : List (ℕ × ℕ × ℕ) := [(137, 13641320250, 13641320255), (137, 0, 0), (137, 0, 0), (137, 0,
  0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0),
  (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137,
  0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0),
  (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137,
  0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0),
  (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (138, 0, 0), (138,
  0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0),
  (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138,
  0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0),
  (138, 0, 0), (111, 0, 0)]

theorem chunk102 : resEq (outer 1 1 23662 10000 840000 839089437882242 839112434667585 1012022749937
  1012022751047 13641156169 13641158174 gs102) 850000 849010802090629 849033917513776 1018846036057
  1018846037172 13652990644 13652992613 = true := by
  decide +kernel

theorem sum102 : 840000 + (gs102.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
