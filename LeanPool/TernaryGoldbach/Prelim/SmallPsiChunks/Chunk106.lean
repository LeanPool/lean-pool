/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 106 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`880000\` through \`890000\`. -/
def gs106 : List (ℕ × ℕ × ℕ) := [(140, 13687836262, 13687836267), (140, 0, 0), (140, 0, 0), (140, 0,
  0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140,
  0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141,
  0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0),
  (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141,
  0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0),
  (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141,
  0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0), (141, 0, 0),
  (15, 0, 0)]

theorem chunk106 : resEq (outer 1 1 23662 10000 880000 879167682589989 879191153850857 1032522828073
  1032522829198 13687676251 13687678122 gs106) 890000 889191121671767 889214709792069 1039369771210
  1039369772340 13698975818 13698977663 = true := by
  decide +kernel

theorem sum106 : 880000 + (gs106.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
