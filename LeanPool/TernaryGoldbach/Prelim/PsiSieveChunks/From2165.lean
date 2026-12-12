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

/-- Prime counts and logarithm checkpoints from `733108997` through `733531583`. -/
def gs2165 : List (ℕ × ℕ × ℕ) := [(24128, 20412837858, 20412837863), (24313, 0, 0), (24619, 0, 0),
  (24823, 0, 0), (24272, 0, 0), (25210, 0, 0), (24864, 0, 0), (25068, 0, 0), (25416, 0, 0), (25211,
  0, 0), (24966, 0, 0), (24578, 0, 0), (24517, 0, 0), (25109, 0, 0), (25355, 0, 0), (24966, 0, 0),
  (25171, 0, 0)]

theorem chunk2165 : resEqT (outerT3 2 1 1 10 733108997 733078973892957083 733081308933249452
  20412804930 20412804969 gs2165)
    733531583 733502626868954430 733504962613305902 20413381193 20413381233 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
