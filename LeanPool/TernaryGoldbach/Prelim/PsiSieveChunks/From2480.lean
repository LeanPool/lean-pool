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

/-- Prime counts and logarithm checkpoints from `862657132` through `863070594`. -/
def gs2480 : List (ℕ × ℕ × ℕ) := [(25617, 20575557565, 20575557570), (25412, 0, 0), (25535, 0, 0),
  (25885, 0, 0), (26276, 0, 0), (26317, 0, 0), (26379, 0, 0), (26667, 0, 0), (26893, 0, 0), (25865,
  0, 0), (25535, 0, 0), (24960, 0, 0), (25782, 0, 0), (25782, 0, 0), (25433, 0, 0), (25124, 0, 0)]

theorem chunk2480 : resEqT (outerT3 2 1 1 10 862657132 862624007401350732 862626522365440210
  20575527856 20575527889 gs2480)
    863070594 863037230230717399 863039745796805373 20576007031 20576007063 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
