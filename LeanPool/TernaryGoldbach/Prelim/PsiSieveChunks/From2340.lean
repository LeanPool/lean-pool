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

/-- Prime counts and logarithm checkpoints from `804676126` through `805078819`. -/
def gs2340 : List (ℕ × ℕ × ℕ) := [(26269, 20505983069, 20505983074), (25920, 0, 0), (26003, 0, 0),
  (25633, 0, 0), (26269, 0, 0), (26085, 0, 0), (26700, 0, 0), (27008, 0, 0), (26741, 0, 0), (27007,
  0, 0), (26639, 0, 0), (28135, 0, 0), (28197, 0, 0), (27685, 0, 0), (28402, 0, 0)]

theorem chunk2340 : resEqT (outerT3 2 1 1 10 804676126 804645661788069154 804648087148010174
  20505950407 20505950444 gs2340)
    805078819 805050084752164318 805052510770859651 20506450726 20506450759 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
