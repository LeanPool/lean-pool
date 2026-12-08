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

/-- Prime counts and logarithm checkpoints from `999917106` through `1000000000`. -/
def gs2813 : List (ℕ × ℕ × ℕ) := [(30962, 20723213901, 20723213906), (31044, 0, 0), (20888, 0, 0)]

theorem chunk2813 : resEqT (outerT3 2 1 1 10 999917106 999884825242900282 999887513007110361
  20723182924 20723182953 gs2813)
    1000000000 999967635190289132 999970323068320645 20723265833 20723265841 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
