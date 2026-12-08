/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 90 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`720000\` through \`730000\`. -/
def gs90 : List (ℕ × ℕ × ℕ) := [(127, 13487182862, 13487182867), (127, 0, 0), (127, 0, 0), (127, 0,
  0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0),
  (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127,
  0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0),
  (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127,
  0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0),
  (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127,
  0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0),
  (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127,
  0, 0), (127, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0),
  (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (128, 0, 0), (81, 0,
  0)]

theorem chunk90 : resEq (outer 1 1 23662 10000 720000 718882846055000 718904335776996 942305038587
  942305039642 13487005229 13487007748 gs90) 730000 729138117870555 729159741407208 949053798132
  949053799192 13500798583 13500801048 = true := by
  decide +kernel

theorem sum90 : 720000 + (gs90.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
