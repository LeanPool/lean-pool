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

/-- Prime counts and logarithm checkpoints from `801393432` through `801811948`. -/
def gs2332 : List (ℕ × ℕ × ℕ) := [(28593, 20501898236, 20501898241), (28273, 0, 0), (28094, 0, 0),
  (27618, 0, 0), (27090, 0, 0), (27528, 0, 0), (27670, 0, 0), (27200, 0, 0), (26850, 0, 0), (27852,
  0, 0), (28296, 0, 0), (28733, 0, 0), (28130, 0, 0), (28397, 0, 0), (28192, 0, 0)]

theorem chunk2332 : resEqT (outerT3 2 1 1 10 801393432 801365407760819144 801367828058821297
  20501862543 20501862577 gs2332)
    801811948 801783363681790678 801785784689917822 20502384641 20502384676 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
