/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 105 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`870000\` through \`880000\`. -/
def gs105 : List (ℕ × ℕ × ℕ) := [(139, 13676408245, 13676408250), (139, 0, 0), (139, 0, 0), (139, 0,
  0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140,
  0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140,
  0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140,
  0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140,
  0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0), (140, 0, 0),
  (68, 0, 0)]

theorem chunk105 : resEq (outer 1 1 23662 10000 870000 869207217894383 869230572491491 1025680144793
  1025680145913 13676247544 13676249450 gs105) 880000 879167682589989 879191153850857 1032522828073
  1032522829198 13687676251 13687678122 = true := by
  decide +kernel

theorem sum105 : 870000 + (gs105.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
