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

/-- Prime counts and logarithm checkpoints from `726071178` through `726481276`. -/
def gs2148 : List (ℕ × ℕ × ℕ) := [(24810, 20403192776, 20403192781), (24984, 0, 0), (24684, 0, 0),
  (24210, 0, 0), (24670, 0, 0), (24654, 0, 0), (24038, 0, 0), (24934, 0, 0), (24504, 0, 0), (23936,
  0, 0), (22900, 0, 0), (23168, 0, 0), (23208, 0, 0), (23500, 0, 0), (24122, 0, 0), (23676, 0, 0),
  (24100, 0, 0)]

theorem chunk2148 : resEqT (outerT3 2 1 1 10 726071178 726046937698274731 726049261191635998
  20403158589 20403158629 gs2148)
    726481276 726457536204134940 726459860366661667 20403723248 20403723285 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
