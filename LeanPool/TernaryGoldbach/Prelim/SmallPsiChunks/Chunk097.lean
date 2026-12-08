/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsiChecker

/-! Certified checkpoint 97 in the small-prime table. -/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallTab

/-- Window lengths and logarithm checkpoints from \`790000\` through \`800000\`. -/
def gs97 : List (ℕ × ℕ × ℕ) := [(133, 13579956562, 13579956567), (133, 0, 0), (133, 0, 0), (133, 0,
  0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0),
  (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133,
  0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0),
  (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133,
  0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0),
  (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133,
  0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0),
  (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (133, 0, 0), (134, 0, 0), (134, 0, 0), (134,
  0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0),
  (134, 0, 0), (134, 0, 0), (134, 0, 0), (134, 0, 0), (11, 0, 0)]

theorem chunk97 : resEq (outer 1 1 23662 10000 790000 788948078303475 788970462776110 996452154447
  996452155542 13579787129 13579789322 gs97) 800000 799069596978632 799092106602724 996452154447
  996452155542 13592365929 13592368086 = true := by
  decide +kernel

theorem sum97 : 790000 + (gs97.map (fun g => g.1)).sum ≤ 1000000 := by decide +kernel

end TernaryGoldbach.Prelim.SmallTab
