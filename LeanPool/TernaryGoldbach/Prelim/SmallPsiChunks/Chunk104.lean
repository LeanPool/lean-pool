/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 104 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from `860000` through `870000`. -/
def gs104 : List (ℕ × ℕ × ℕ) := [(139, 13664849281, 13664849286), (139, 0, 0), (139, 0, 0), (139, 0,
  0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0),
  (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139,
  0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0),
  (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139,
  0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0),
  (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139,
  0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0),
  (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139,
  0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0),
  (131, 0, 0)]

theorem chunk104 : resEq (outer 1 1 23662 10000 860000 858913409515164 858936642475523 1018846036057
  1018846037172 13664686703 13664688636 gs104) 870000 869207217894383 869230572491491 1025680144793
  1025680145913 13676247544 13676249450 = true := by
  decide +kernel

theorem sum104 : 860000 + (gs104.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
