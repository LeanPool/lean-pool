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

/-- Prime counts and logarithm checkpoints from `973450586` through `973869725`. -/
def gs2749 : List (ℕ × ℕ × ℕ) := [(25954, 20696384281, 20696384286), (26762, 0, 0), (27216, 0, 0),
  (27672, 0, 0), (28128, 0, 0), (27692, 0, 0), (28356, 0, 0), (28375, 0, 0), (28666, 0, 0), (28169,
  0, 0), (28459, 0, 0), (28438, 0, 0), (28541, 0, 0), (28252, 0, 0), (28459, 0, 0)]

theorem chunk2749 : resEqT (outerT3 2 1 1 10 973450586 973414140652276077 973416793386983244
  20696357608 20696357635 gs2749)
    973869725 973835108628614709 973837761947643553 20696788085 20696788115 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
