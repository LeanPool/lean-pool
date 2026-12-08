/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 24 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`69408\` through \`70000\`. -/
def gs24 : List (ℕ × ℕ × ℕ) := [(39, 11148319148, 11148319153), (39, 0, 0), (39, 0, 0), (39, 0, 0),
  (39, 0, 0), (39, 0, 0), (39, 0, 0), (39, 0, 0), (39, 0, 0), (39, 0, 0), (39, 0, 0), (39, 0, 0),
  (39, 0, 0), (39, 0, 0), (39, 0, 0), (7, 0, 0)]

theorem chunk24 : resEq (outer 1 1 23662 10000 69408 69039824116987 69047084486356 306973239697
  306973240177 11147715020 11147799818 gs24) 70000 69541652331916 69548937643344 306973239697
  306973240177 11156248317 11156252728 = true := by
  decide +kernel

theorem sum24 : 69408 + (gs24.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
