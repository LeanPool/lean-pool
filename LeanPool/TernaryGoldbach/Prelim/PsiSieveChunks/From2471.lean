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

/-- Prime counts and logarithm checkpoints from `858960118` through `859367346`. -/
def gs2471 : List (ℕ × ℕ × ℕ) := [(25538, 20571262779, 20571262784), (25764, 0, 0), (25690, 0, 0),
  (26106, 0, 0), (25746, 0, 0), (26990, 0, 0), (28054, 0, 0), (28620, 0, 0), (29004, 0, 0), (28428,
  0, 0), (27752, 0, 0), (27082, 0, 0), (27240, 0, 0), (27158, 0, 0), (28056, 0, 0)]

theorem chunk2471 : resEqT (outerT3 2 1 1 10 858960118 858935305158803466 858937814564527413
  20571233035 20571233070 gs2471)
    859367346 859339698816567408 859342208844837179 20571707015 20571707049 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
