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

/-- Prime counts and logarithm checkpoints from `714486676` through `714887152`. -/
def gs2120 : List (ℕ × ℕ × ℕ) := [(22722, 20387106706, 20387106711), (23174, 0, 0), (24390, 0, 0),
  (24330, 0, 0), (24474, 0, 0), (24390, 0, 0), (24744, 0, 0), (25080, 0, 0), (25636, 0, 0), (25514,
  0, 0), (26152, 0, 0), (26078, 0, 0), (26446, 0, 0), (26240, 0, 0), (25774, 0, 0), (25332, 0, 0)]

theorem chunk2120 : resEqT (outerT3 2 1 1 10 714486676 714464017036260962 714466320719658553
  20387074890 20387074928 gs2120)
    714887152 714862181761416943 714864486130434345 20387635239 20387635278 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
