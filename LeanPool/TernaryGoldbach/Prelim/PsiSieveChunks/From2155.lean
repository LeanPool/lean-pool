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

/-- Prime counts and logarithm checkpoints from `728943906` through `729368328`. -/
def gs2155 : List (ℕ × ℕ × ℕ) := [(25206, 20407141916, 20407141921), (25578, 0, 0), (25320, 0, 0),
  (26002, 0, 0), (26868, 0, 0), (27032, 0, 0), (27327, 0, 0), (26796, 0, 0), (26368, 0, 0), (26918,
  0, 0), (26755, 0, 0), (26653, 0, 0), (26776, 0, 0), (26857, 0, 0), (26840, 0, 0), (27126, 0, 0)]

theorem chunk2155 : resEqT (outerT3 2 1 1 10 728943906 728919712894389727 728922041037482979
  20407107320 20407107358 gs2155)
    729368328 729341553878944707 729343882774937489 20407689394 20407689433 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
