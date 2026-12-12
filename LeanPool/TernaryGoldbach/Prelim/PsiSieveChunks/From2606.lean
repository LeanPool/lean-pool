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

/-- Prime counts and logarithm checkpoints from `914305723` through `914727802`. -/
def gs2606 : List (ℕ × ℕ × ℕ) := [(25586, 20633703544, 20633703549), (25360, 0, 0), (25504, 0, 0),
  (25277, 0, 0), (25360, 0, 0), (25360, 0, 0), (26391, 0, 0), (26557, 0, 0), (26226, 0, 0), (26433,
  0, 0), (26908, 0, 0), (27217, 0, 0), (27155, 0, 0), (28043, 0, 0), (27485, 0, 0), (27217, 0, 0)]

theorem chunk2606 : resEqT (outerT3 2 1 1 10 914305723 914270834930680946 914273411299340961
  20633675548 20633675578 gs2606)
    914727802 914694036047149484 914696613008330292 20634137081 20634137110 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
