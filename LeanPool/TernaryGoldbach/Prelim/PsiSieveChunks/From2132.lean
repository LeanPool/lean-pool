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

/-- Prime counts and logarithm checkpoints from `719454774` through `719854822`. -/
def gs2132 : List (ℕ × ℕ × ℕ) := [(26840, 20394041528, 20394041533), (26666, 0, 0), (26286, 0, 0),
  (26040, 0, 0), (26762, 0, 0), (27240, 0, 0), (26351, 0, 0), (26615, 0, 0), (26799, 0, 0), (26881,
  0, 0), (26595, 0, 0), (26983, 0, 0), (26840, 0, 0), (26504, 0, 0), (26646, 0, 0)]

theorem chunk2132 : resEqT (outerT3 2 1 1 10 719454774 719427968966803226 719430281404168617
  20394004203 20394004245 gs2132)
    719854822 719828532700437503 719830845866152352 20394560094 20394560135 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
