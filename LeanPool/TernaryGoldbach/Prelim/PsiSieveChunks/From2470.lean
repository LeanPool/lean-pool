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

/-- Prime counts and logarithm checkpoints from `858555472` through `858960118`. -/
def gs2470 : List (ℕ × ℕ × ℕ) := [(26694, 20570792940, 20570792945), (26406, 0, 0), (26514, 0, 0),
  (26216, 0, 0), (25990, 0, 0), (25710, 0, 0), (25200, 0, 0), (24336, 0, 0), (24084, 0, 0), (24776,
  0, 0), (24940, 0, 0), (25094, 0, 0), (24954, 0, 0), (24192, 0, 0), (24310, 0, 0), (25230, 0, 0)]

theorem chunk2470 : resEqT (outerT3 2 1 1 10 858555472 858529172260774983 858531681084069966
  20570761833 20570761867 gs2470)
    858960118 858935305158803466 858937814564527413 20571233035 20571233070 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
