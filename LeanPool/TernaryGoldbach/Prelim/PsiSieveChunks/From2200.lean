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

/-- Prime counts and logarithm checkpoints from `747576970` through `747995629`. -/
def gs2200 : List (ℕ × ℕ × ℕ) := [(20433, 20432375157, 20432375162), (20576, 0, 0), (20148, 0, 0),
  (20596, 0, 0), (20147, 0, 0), (20454, 0, 0), (20556, 0, 0), (20576, 0, 0), (20699, 0, 0), (21639,
  0, 0), (21434, 0, 0), (21210, 0, 0), (21312, 0, 0), (20556, 0, 0), (20904, 0, 0), (21087, 0, 0),
  (21517, 0, 0), (21393, 0, 0), (21926, 0, 0), (21496, 0, 0)]

theorem chunk2200 : resEqT (outerT3 2 1 1 10 747576970 747542720142630837 747545077946038722
  20432347808 20432347848 gs2200)
    747995629 747963202911352290 747965561291556212 20432907673 20432907711 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
