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

/-- Prime counts and logarithm checkpoints from `791903460` through `792312150`. -/
def gs2309 : List (ℕ × ℕ × ℕ) := [(25654, 20489982441, 20489982446), (25654, 0, 0), (26700, 0, 0),
  (27150, 0, 0), (26740, 0, 0), (26310, 0, 0), (25737, 0, 0), (24855, 0, 0), (25327, 0, 0), (25266,
  0, 0), (24876, 0, 0), (25163, 0, 0), (25163, 0, 0), (24896, 0, 0), (24631, 0, 0), (24568, 0, 0)]

theorem chunk2309 : resEqT (outerT3 2 1 1 10 791903460 791872832823768904 791875238422944818
  20489950030 20489950065 gs2309)
    792312150 792280464691326237 792282870932972054 20490465981 20490466019 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
