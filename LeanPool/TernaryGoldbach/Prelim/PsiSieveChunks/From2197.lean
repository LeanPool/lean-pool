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

/-- Prime counts and logarithm checkpoints from `746349177` through `746761774`. -/
def gs2197 : List (ℕ × ℕ × ℕ) := [(24170, 20430736496, 20430736501), (23354, 0, 0), (22985, 0, 0),
  (22822, 0, 0), (22740, 0, 0), (22495, 0, 0), (22986, 0, 0), (23701, 0, 0), (23578, 0, 0), (23639,
  0, 0), (23211, 0, 0), (22638, 0, 0), (22271, 0, 0), (22618, 0, 0), (22454, 0, 0), (22557, 0, 0),
  (22721, 0, 0), (21657, 0, 0)]

theorem chunk2197 : resEqT (outerT3 2 1 1 10 746349177 746318709037052432 746321065135337391
  20430704095 20430704133 gs2197)
    746761774 746728063845983715 746730420560237192 20431256763 20431256802 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
