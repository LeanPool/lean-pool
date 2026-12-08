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

/-- Prime counts and logarithm checkpoints from `868018858` through `868422626`. -/
def gs2493 : List (ℕ × ℕ × ℕ) := [(28584, 20581756925, 20581756930), (28650, 0, 0), (28376, 0, 0),
  (28110, 0, 0), (28744, 0, 0), (29060, 0, 0), (29976, 0, 0), (29373, 0, 0), (29516, 0, 0), (29413,
  0, 0), (28651, 0, 0), (28342, 0, 0), (28548, 0, 0), (28425, 0, 0)]

theorem chunk2493 : resEqT (outerT3 2 1 1 10 868018858 867990148480645723 867992671635324552
  20581723983 20581724015 gs2493)
    868422626 868392360744120790 868394884548415693 20582189034 20582189067 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
