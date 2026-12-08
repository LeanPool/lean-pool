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

/-- Prime counts and logarithm checkpoints from `798903850` through `799324878`. -/
def gs2326 : List (ℕ × ℕ × ℕ) := [(24638, 20498781995, 20498782000), (25462, 0, 0), (25590, 0, 0),
  (25296, 0, 0), (26124, 0, 0), (26790, 0, 0), (26820, 0, 0), (26172, 0, 0), (26546, 0, 0), (26220,
  0, 0), (26394, 0, 0), (26338, 0, 0), (26498, 0, 0), (27178, 0, 0), (27524, 0, 0), (27438, 0, 0)]

theorem chunk2326 : resEqT (outerT3 2 1 1 10 798903850 798880177396798530 798882593717794468
  20498751139 20498751176 gs2326)
    799324878 799297844495943800 799300261488873577 20499278008 20499278045 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
