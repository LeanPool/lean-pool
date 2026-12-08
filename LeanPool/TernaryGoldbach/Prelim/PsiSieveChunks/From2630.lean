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

/-- Prime counts and logarithm checkpoints from `924275791` through `924699661`. -/
def gs2630 : List (ℕ × ℕ × ℕ) := [(28346, 20644551726, 20644551731), (27809, 0, 0), (28366, 0, 0),
  (28491, 0, 0), (27995, 0, 0), (27768, 0, 0), (27376, 0, 0), (27933, 0, 0), (27458, 0, 0), (28615,
  0, 0), (28738, 0, 0), (28966, 0, 0), (28862, 0, 0), (28636, 0, 0), (28511, 0, 0)]

theorem chunk2630 : resEqT (outerT3 2 1 1 10 924275791 924243333455805290 924245924799532634
  20644521043 20644521074 gs2630)
    924699661 924667644701357344 924670236673812795 20644979536 20644979569 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
