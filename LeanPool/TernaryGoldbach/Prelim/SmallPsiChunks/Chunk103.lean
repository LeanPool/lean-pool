/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 103 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`850000\` through \`860000\`. -/
def gs103 : List (ℕ × ℕ × ℕ) := [(138, 13653153966, 13653153971), (138, 0, 0), (138, 0, 0), (138, 0,
  0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0),
  (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138,
  0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0),
  (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138,
  0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0),
  (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138,
  0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0),
  (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138, 0, 0), (138,
  0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0), (139, 0, 0),
  (139, 0, 0), (56, 0, 0)]

theorem chunk103 : resEq (outer 1 1 23662 10000 850000 849010802090629 849033917513776 1018846036057
  1018846037172 13652990644 13652992613 gs103) 860000 858913409515164 858936642475523 1018846036057
  1018846037172 13664686703 13664688636 = true := by
  decide +kernel

theorem sum103 : 850000 + (gs103.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
