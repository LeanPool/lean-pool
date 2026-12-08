/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 99 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`810000\` through \`820000\`. -/
def gs99 : List (ℕ × ℕ × ℕ) := [(135, 13604956177, 13604956182), (135, 0, 0), (135, 0, 0), (135, 0,
  0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0),
  (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135,
  0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0),
  (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135,
  0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0),
  (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135,
  0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0),
  (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135,
  0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0), (135, 0, 0),
  (135, 0, 0), (135, 0, 0), (135, 0, 0), (10, 0, 0)]

theorem chunk99 : resEq (outer 1 1 23662 10000 810000 809023667727647 809046299675304 996452154447
  996452155542 13604788467 13604790579 gs99) 820000 819000419028304 819023173009242 996452154447
  996452155542 13617058579 13617060660 = true := by
  decide +kernel

theorem sum99 : 810000 + (gs99.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
