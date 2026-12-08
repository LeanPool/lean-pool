/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 89 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`710000\` through \`720000\`. -/
def gs89 : List (ℕ × ℕ × ℕ) := [(126, 13473197696, 13473197701), (126, 0, 0), (126, 0, 0), (126, 0,
  0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0),
  (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126,
  0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0),
  (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126,
  0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0),
  (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126,
  0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (127, 0, 0),
  (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127,
  0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0),
  (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127, 0, 0), (127,
  0, 0), (22, 0, 0)]

theorem chunk89 : resEq (outer 1 1 23662 10000 710000 709136919652764 709158281046126 942305038587
  942305039642 13473018965 13473021535 gs89) 720000 718882846055000 718904335776996 942305038587
  942305039642 13487005229 13487007748 = true := by
  decide +kernel

theorem sum89 : 710000 + (gs89.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
