/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 98 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`800000\` through \`810000\`. -/
def gs98 : List (ℕ × ℕ × ℕ) := [(134, 13592534490, 13592534495), (134, 0, 0), (134, 0, 0), (134, 0,
  0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0),
  (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134,
  0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0),
  (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134,
  0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0),
  (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134,
  0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0),
  (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134,
  0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0),
  (134, 0, 0), (134, 0, 0), (134, 0, 0), (84, 0, 0)]

theorem chunk98 : resEq (outer 1 1 23662 10000 800000 799069596978632 799092106602724 996452154447
  996452155542 13592365929 13592368086 gs98) 810000 809023667727647 809046299675304 996452154447
  996452155542 13604788467 13604790579 = true := by
  decide +kernel

theorem sum98 : 800000 + (gs98.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
