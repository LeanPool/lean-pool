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

/-- Prime counts and logarithm checkpoints from `935449028` through `935849761`. -/
def gs2657 : List (ℕ × ℕ × ℕ) := [(25946, 20656564949, 20656564954), (26234, 0, 0), (25595, 0, 0),
  (26586, 0, 0), (27081, 0, 0), (26359, 0, 0), (26359, 0, 0), (26999, 0, 0), (27371, 0, 0), (27041,
  0, 0), (27267, 0, 0), (26752, 0, 0), (26380, 0, 0), (27082, 0, 0), (27681, 0, 0)]

theorem chunk2657 : resEqT (outerT3 2 1 1 10 935449028 935413803913461619 935416409665465085
  20656537201 20656537232 gs2657)
    935849761 935816362407467218 935818968716409611 20656965494 20656965526 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
