/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 111 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from `930000` through `940000`. -/
def gs111 : List (ℕ × ℕ × ℕ) := [(144, 13743094689, 13743094694), (144, 0, 0), (144, 0, 0), (144, 0,
  0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0),
  (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144,
  0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0),
  (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (144, 0, 0), (145, 0, 0), (145, 0, 0), (145,
  0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0),
  (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145,
  0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0),
  (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145,
  0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (145, 0, 0), (26, 0, 0)]

theorem chunk111 : resEq (outer 1 1 23662 10000 930000 929243060263688 929267107353046 1061091383380
  1061091384530 13742939002 13742940727 gs111) 940000 939045537483162 939069695163117 1067965581873
  1067965583028 13753634301 13753636001 = true := by
  decide +kernel

theorem sum111 : 930000 + (gs111.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
