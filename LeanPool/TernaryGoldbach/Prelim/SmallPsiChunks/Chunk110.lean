/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 110 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`920000\` through \`930000\`. -/
def gs110 : List (ℕ × ℕ × ℕ) := [(143, 13732284369, 13732284374), (143, 0, 0), (143, 0, 0), (143, 0,
  0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0),
  (143, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144,
  0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0),
  (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144,
  0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0),
  (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144,
  0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0),
  (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144,
  0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (76, 0, 0)]

theorem chunk110 : resEq (outer 1 1 23662 10000 920000 919077348474374 919101280221294 1057657396178
  1057657397323 13732128071 13732129827 gs110) 930000 929243060263688 929267107353046 1061091383380
  1061091384530 13742939002 13742940727 = true := by
  decide +kernel

theorem sum110 : 920000 + (gs110.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
