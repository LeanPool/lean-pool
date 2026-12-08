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

/-- Prime counts and logarithm checkpoints from `790663148` through `791068877`. -/
def gs2306 : List (ℕ × ℕ × ℕ) := [(26082, 20488415564, 20488415569), (26739, 0, 0), (27947, 0, 0),
  (27578, 0, 0), (28255, 0, 0), (27722, 0, 0), (27886, 0, 0), (27824, 0, 0), (27640, 0, 0), (27046,
  0, 0), (26760, 0, 0), (26001, 0, 0), (25468, 0, 0), (26042, 0, 0), (26739, 0, 0)]

theorem chunk2306 : resEqT (outerT3 2 1 1 10 790663148 790632993432116316 790635397010188487
  20488382561 20488382599 gs2306)
    791068877 791039754031897801 791042158289838700 20488895581 20488895617 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
