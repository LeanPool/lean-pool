/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 101 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`830000\` through \`840000\`. -/
def gs101 : List (ℕ × ℕ × ℕ) := [(136, 13629344819, 13629344824), (136, 0, 0), (136, 0, 0), (136, 0,
  0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0),
  (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136,
  0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0),
  (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (136, 0, 0), (137, 0, 0), (137, 0, 0), (137,
  0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0),
  (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137,
  0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0),
  (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137,
  0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0), (137, 0, 0),
  (137, 0, 0), (137, 0, 0), (30, 0, 0)]

theorem chunk101 : resEq (outer 1 1 23662 10000 830000 829149509194242 829172386273000 1012022749937
  1012022751047 13629179954 13629181994 gs101) 840000 839089437882242 839112434667585 1012022749937
  1012022751047 13641156169 13641158174 = true := by
  decide +kernel

theorem sum101 : 830000 + (gs101.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
