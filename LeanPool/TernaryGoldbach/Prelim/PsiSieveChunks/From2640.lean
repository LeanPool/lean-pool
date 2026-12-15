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

/-- Prime counts and logarithm checkpoints from `928433475` through `928850644`. -/
def gs2640 : List (ℕ × ℕ × ℕ) := [(26143, 20649037444, 20649037449), (26968, 0, 0), (26370, 0, 0),
  (26617, 0, 0), (26308, 0, 0), (25276, 0, 0), (26101, 0, 0), (26618, 0, 0), (26225, 0, 0), (26535,
  0, 0), (26824, 0, 0), (26061, 0, 0), (25668, 0, 0), (25730, 0, 0), (24697, 0, 0), (25028, 0, 0)]

theorem chunk2640 : resEqT (outerT3 2 1 1 10 928433475 928398677765194866 928401275272558992
  20649009269 20649009303 gs2640)
    928850644 928815275771556741 928817873845935598 20649458499 20649458532 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
