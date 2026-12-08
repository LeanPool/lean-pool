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

/-- Prime counts and logarithm checkpoints from `271101089` through `271510324`. -/
def gs1033 : List (ℕ × ℕ × ℕ) := [(12661, 19418049030, 19418049035), (12700, 0, 0), (12661, 0, 0),
  (12526, 0, 0), (12603, 0, 0), (12467, 0, 0), (12273, 0, 0), (11788, 0, 0), (11496, 0, 0), (11108,
  0, 0), (10817, 0, 0), (11030, 0, 0), (11633, 0, 0), (11341, 0, 0), (11924, 0, 0), (11399, 0, 0),
  (11322, 0, 0), (11186, 0, 0), (11496, 0, 0), (11575, 0, 0), (11574, 0, 0), (11671, 0, 0), (11575,
  0, 0), (11788, 0, 0), (12137, 0, 0), (11963, 0, 0), (11749, 0, 0), (11594, 0, 0), (11420, 0, 0),
  (11030, 0, 0), (11458, 0, 0), (11439, 0, 0), (11128, 0, 0), (11361, 0, 0), (11342, 0, 0)]

theorem chunk1033 : resEqT (outerT3 2 1 1 10 271101089 271080820194075700 271082269049365500
  19418002277 19418002384 gs1033)
    271510324 271488400037153918 271489849799562865 19419510671 19419510773 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
