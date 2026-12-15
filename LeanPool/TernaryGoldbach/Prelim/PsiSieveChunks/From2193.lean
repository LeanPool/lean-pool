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

/-- Prime counts and logarithm checkpoints from `744698143` through `745118418`. -/
def gs2193 : List (ℕ × ℕ × ℕ) := [(27212, 20428526055, 20428526060), (26987, 0, 0), (26640, 0, 0),
  (26619, 0, 0), (26415, 0, 0), (26171, 0, 0), (25495, 0, 0), (25701, 0, 0), (25394, 0, 0), (26047,
  0, 0), (25905, 0, 0), (25659, 0, 0), (26743, 0, 0), (26415, 0, 0), (26293, 0, 0), (26579, 0, 0)]

theorem chunk2193 : resEqT (outerT3 2 1 1 10 744698143 744670777292103906 744673130678556749
  20428489497 20428489537 gs2193)
    745118418 745090424774623443 745092778886030688 20429053696 20429053734 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
