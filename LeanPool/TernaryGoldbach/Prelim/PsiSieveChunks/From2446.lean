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

/-- Prime counts and logarithm checkpoints from `848615560` through `849019866`. -/
def gs2446 : List (ℕ × ℕ × ℕ) := [(26372, 20559147900, 20559147905), (27010, 0, 0), (27434, 0, 0),
  (26104, 0, 0), (25182, 0, 0), (24770, 0, 0), (24520, 0, 0), (24864, 0, 0), (24780, 0, 0), (24984,
  0, 0), (25038, 0, 0), (24422, 0, 0), (25056, 0, 0), (24624, 0, 0), (24948, 0, 0), (24198, 0, 0)]

theorem chunk2446 : resEqT (outerT3 2 1 1 10 848615560 848588206819304589 848590700863084026
  20559116809 20559116844 gs2446)
    849019866 848996083554251416 848998578189728683 20559593127 20559593160 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
