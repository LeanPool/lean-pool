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

/-- Prime counts and logarithm checkpoints from `849019866` through `849443710`. -/
def gs2447 : List (ℕ × ℕ × ℕ) := [(23814, 20559621189, 20559621194), (24118, 0, 0), (24150, 0, 0),
  (23642, 0, 0), (23922, 0, 0), (24280, 0, 0), (24146, 0, 0), (24760, 0, 0), (24992, 0, 0), (25798,
  0, 0), (25514, 0, 0), (25426, 0, 0), (26040, 0, 0), (26172, 0, 0), (26010, 0, 0), (25220, 0, 0),
  (25840, 0, 0)]

theorem chunk2447 : resEqT (outerT3 2 1 1 10 849019866 848996083554251416 848998578189728683
  20559593127 20559593160 gs2447)
    849443710 849418279619812432 849420774859146034 20560092217 20560092250 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
