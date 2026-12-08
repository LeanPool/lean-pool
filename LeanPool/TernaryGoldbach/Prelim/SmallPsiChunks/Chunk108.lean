/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 108 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`900000\` through \`910000\`. -/
def gs108 : List (ℕ × ℕ × ℕ) := [(142, 13710307805, 13710307810), (142, 0, 0), (142, 0, 0), (142, 0,
  0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0),
  (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142,
  0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0),
  (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142,
  0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0),
  (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142,
  0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0),
  (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (143,
  0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (143, 0, 0), (53, 0, 0)]

theorem chunk108 : resEq (outer 1 1 23662 10000 900000 899044600223899 899068302355544 1046223070301
  1046223071436 13710149137 13710150946 gs108) 910000 909358850426667 909382671024430 1053082685202
  1053082686342 13721198990 13721200770 = true := by
  decide +kernel

theorem sum108 : 900000 + (gs108.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
