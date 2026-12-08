/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 22 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`58603\` through \`60000\`. -/
def gs22 : List (ℕ × ℕ × ℕ) := [(36, 10979155281, 10979155286), (36, 0, 0), (36, 0, 0), (36, 0, 0),
  (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0),
  (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0),
  (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0),
  (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0), (36, 0, 0),
  (36, 0, 0), (36, 0, 0), (29, 0, 0)]

theorem chunk22 : resEq (outer 1 1 23662 10000 58603 58428358518170 58435020148807 284821225120
  284821225570 10978490834 10978591527 gs22) 60000 59813091299149 59819830154921 285919837406
  285919837861 11002092887 11002106799 = true := by
  decide +kernel

theorem sum22 : 58603 + (gs22.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
