/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 109 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from `910000` through `920000`. -/
def gs109 : List (ℕ × ℕ × ℕ) := [(143, 13721357007, 13721357012), (143, 0, 0), (143, 0, 0), (143, 0,
  0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0),
  (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143,
  0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0),
  (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143,
  0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0),
  (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143,
  0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0),
  (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143,
  0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (133, 0, 0)]

theorem chunk109 : resEq (outer 1 1 23662 10000 910000 909358850426667 909382671024430 1053082685202
  1053082686342 13721198990 13721200770 gs109) 920000 919077348474374 919101280221294 1057657396178
  1057657397323 13732128071 13732129827 = true := by
  decide +kernel

theorem sum109 : 910000 + (gs109.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
