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

/-- Prime counts and logarithm checkpoints from `833311852` through `833724712`. -/
def gs2409 : List (ℕ × ℕ × ℕ) := [(28081, 20540952197, 20540952202), (27833, 0, 0), (28512, 0, 0),
  (28019, 0, 0), (28348, 0, 0), (28325, 0, 0), (28572, 0, 0), (28104, 0, 0), (28026, 0, 0), (27310,
  0, 0), (27060, 0, 0), (26516, 0, 0), (25888, 0, 0), (25800, 0, 0), (26466, 0, 0)]

theorem chunk2409 : resEqT (outerT3 2 1 1 10 833311852 833282198766160718 833284669708085683
  20540918486 20540918518 gs2409)
    833724712 833698650033571019 833701121646090426 20541413806 20541413840 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
