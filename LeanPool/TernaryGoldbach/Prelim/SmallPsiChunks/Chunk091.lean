/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 91 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`730000\` through \`740000\`. -/
def gs91 : List (ℕ × ℕ × ℕ) := [(128, 13500975138, 13500975143), (128, 0, 0), (128, 0, 0), (128, 0,
  0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0),
  (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128,
  0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0),
  (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128,
  0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0),
  (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128,
  0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0),
  (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128,
  0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0),
  (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (129, 0, 0), (129, 0, 0), (129, 0, 0), (13, 0,
  0)]

theorem chunk91 : resEq (outer 1 1 23662 10000 730000 729138117870555 729159741407208 949053798132
  949053799192 13500798583 13500801048 gs91) 740000 739160766411705 739182520109709 962563004967
  962563006037 13514404254 13514406673 = true := by
  decide +kernel

theorem sum91 : 730000 + (gs91.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
