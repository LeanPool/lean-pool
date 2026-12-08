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

/-- Prime counts and logarithm checkpoints from `801811948` through `802226053`. -/
def gs2333 : List (ℕ × ℕ × ℕ) := [(28048, 20502419637, 20502419642), (27843, 0, 0), (28622, 0, 0),
  (28377, 0, 0), (27064, 0, 0), (27023, 0, 0), (27126, 0, 0), (27393, 0, 0), (26838, 0, 0), (27598,
  0, 0), (27639, 0, 0), (27618, 0, 0), (27310, 0, 0), (27578, 0, 0), (28028, 0, 0)]

theorem chunk2333 : resEqT (outerT3 2 1 1 10 801811948 801783363681790678 801785784689917822
  20502384641 20502384676 gs2333)
    802226053 802197865279717013 802200286984273028 20502900970 20502901005 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
