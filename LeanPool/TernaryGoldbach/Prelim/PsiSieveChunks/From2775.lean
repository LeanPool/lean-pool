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

/-- Prime counts and logarithm checkpoints from `984175874` through `984591735`. -/
def gs2775 : List (ℕ × ℕ × ℕ) := [(28163, 20707343786, 20707343791), (27541, 0, 0), (27666, 0, 0),
  (27521, 0, 0), (27355, 0, 0), (28018, 0, 0), (28122, 0, 0), (27376, 0, 0), (26880, 0, 0), (26858,
  0, 0), (28598, 0, 0), (28225, 0, 0), (28267, 0, 0), (27563, 0, 0), (27708, 0, 0)]

theorem chunk2775 : resEqT (outerT3 2 1 1 10 984175874 984141293946201579 984143959576697999
  20707315157 20707315190 gs2775)
    984591735 984556665940227455 984559332136067720 20707737616 20707737646 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
