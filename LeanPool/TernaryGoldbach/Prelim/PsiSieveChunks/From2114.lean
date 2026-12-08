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

/-- Prime counts and logarithm checkpoints from `712021678` through `712424962`. -/
def gs2114 : List (ℕ × ℕ × ℕ) := [(23630, 20383652100, 20383652105), (23974, 0, 0), (23864, 0, 0),
  (22932, 0, 0), (23124, 0, 0), (22794, 0, 0), (22746, 0, 0), (21988, 0, 0), (21960, 0, 0), (21828,
  0, 0), (22058, 0, 0), (22326, 0, 0), (22050, 0, 0), (21948, 0, 0), (22132, 0, 0), (21674, 0, 0),
  (21292, 0, 0), (20964, 0, 0)]

theorem chunk2114 : resEqT (outerT3 2 1 1 10 712021678 711998329748004581 712000629657680956
  20383618896 20383618938 gs2114)
    712424962 712404356384058934 712406656921516687 20384185130 20384185169 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
