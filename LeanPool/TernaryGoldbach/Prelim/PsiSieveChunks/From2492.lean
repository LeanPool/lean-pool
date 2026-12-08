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

/-- Prime counts and logarithm checkpoints from `867610012` through `868018858`. -/
def gs2492 : List (ℕ × ℕ × ℕ) := [(29028, 20581286331, 20581286336), (29612, 0, 0), (29260, 0, 0),
  (28644, 0, 0), (28704, 0, 0), (28976, 0, 0), (30036, 0, 0), (29286, 0, 0), (29597, 0, 0), (29515,
  0, 0), (29392, 0, 0), (28694, 0, 0), (28990, 0, 0), (29112, 0, 0)]

theorem chunk2492 : resEqT (outerT3 2 1 1 10 867610012 867582799975591810 867585322463826629
  20581252861 20581252895 gs2492)
    868018858 867990148480645723 867992671635324552 20581723983 20581724015 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
