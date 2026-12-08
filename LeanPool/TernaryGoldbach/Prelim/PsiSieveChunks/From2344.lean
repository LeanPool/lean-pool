/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.PsiSieveChecker

/-!
# Kernel replay of a segment of the prime-counting sieve
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SieveTab

/-- Prime counts and logarithm checkpoints from `806330196` through `806735646`. -/
def gs2344 : List (ℕ × ℕ × ℕ) := [(25684, 20508035739, 20508035744), (25692, 0, 0), (24968, 0, 0),
  (25200, 0, 0), (25830, 0, 0), (25432, 0, 0), (26060, 0, 0), (25714, 0, 0), (25602, 0, 0), (24794,
  0, 0), (24898, 0, 0), (25236, 0, 0), (24704, 0, 0), (24940, 0, 0), (25098, 0, 0), (25598, 0, 0)]

theorem chunk2344 : resEqT (outerT3 2 1 1 10 806330196 806304367286609497 806306795418541175
  20508003873 20508003907 gs2344)
    806735646 806710450924344263 806712879678873896 20508506580 20508506614 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
