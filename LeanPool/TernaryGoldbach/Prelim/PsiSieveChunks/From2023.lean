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

/-- Prime counts and logarithm checkpoints from `674584926` through `675001462`. -/
def gs2023 : List (ℕ × ℕ × ℕ) := [(24066, 20329643807, 20329643812), (24066, 0, 0), (23674, 0, 0),
  (24510, 0, 0), (24764, 0, 0), (25086, 0, 0), (25386, 0, 0), (24774, 0, 0), (24654, 0, 0), (24594,
  0, 0), (24480, 0, 0), (24618, 0, 0), (24534, 0, 0), (24690, 0, 0), (24360, 0, 0), (24018, 0, 0),
  (24262, 0, 0)]

theorem chunk2023 : resEqT (outerT3 2 1 1 10 674584926 674560917690023684 674563156268865001
  20329608115 20329608156 gs2023)
    675001462 674977558638827476 674979797962398589 20330225393 20330225433 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
