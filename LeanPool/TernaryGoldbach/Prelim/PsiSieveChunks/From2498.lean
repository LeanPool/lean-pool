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

/-- Prime counts and logarithm checkpoints from `870038026` through `870464556`. -/
def gs2498 : List (ℕ × ℕ × ℕ) := [(28974, 20584080776, 20584080781), (29150, 0, 0), (28948, 0, 0),
  (27972, 0, 0), (28478, 0, 0), (28294, 0, 0), (28380, 0, 0), (28974, 0, 0), (28820, 0, 0), (28582,
  0, 0), (28428, 0, 0), (28106, 0, 0), (27618, 0, 0), (27762, 0, 0), (28044, 0, 0)]

theorem chunk2498 : resEqT (outerT3 2 1 1 10 870038026 870009636844042053 870012163257784000
  20584047460 20584047494 gs2498)
    870464556 870436925250601113 870439452343128233 20584537583 20584537617 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
