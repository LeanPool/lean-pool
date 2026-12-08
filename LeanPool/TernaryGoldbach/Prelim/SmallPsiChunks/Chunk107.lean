/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 107 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`890000\` through \`900000\`. -/
def gs107 : List (ℕ × ℕ × ℕ) := [(141, 13699135154, 13699135159), (141, 0, 0), (141, 0, 0), (141, 0,
  0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0),
  (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141,
  0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0),
  (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141,
  0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0),
  (141, 0, 0), (141, 0, 0), (141, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142,
  0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0),
  (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142,
  0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (142, 0, 0), (104, 0, 0)]

theorem chunk107 : resEq (outer 1 1 23662 10000 890000 889191121671767 889214709792069 1039369771210
  1039369772340 13698975818 13698977663 gs107) 900000 899044600223899 899068302355544 1046223070301
  1046223071436 13710149137 13710150946 = true := by
  decide +kernel

theorem sum107 : 890000 + (gs107.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
