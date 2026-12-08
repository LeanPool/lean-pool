/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 88 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`700000\` through \`710000\`. -/
def gs88 : List (ℕ × ℕ × ℕ) := [(125, 13459014167, 13459014172), (125, 0, 0), (125, 0, 0), (125, 0,
  0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0),
  (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125,
  0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0),
  (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125,
  0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0),
  (125, 0, 0), (125, 0, 0), (125, 0, 0), (125, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126,
  0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0),
  (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126,
  0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0),
  (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126, 0, 0), (126,
  0, 0), (91, 0, 0)]

theorem chunk88 : resEq (outer 1 1 23662 10000 700000 698862445372480 698883670411265 927716895689
  927716896729 13458834305 13458836930 gs88) 710000 709136919652764 709158281046126 942305038587
  942305039642 13473018965 13473021535 = true := by
  decide +kernel

theorem sum88 : 700000 + (gs88.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
