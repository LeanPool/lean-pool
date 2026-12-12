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

/-- Prime counts and logarithm checkpoints from `915138191` through `915553665`. -/
def gs2608 : List (ℕ × ℕ × ℕ) := [(28353, 20634616619, 20634616624), (28353, 0, 0), (27692, 0, 0),
  (27425, 0, 0), (26805, 0, 0), (27714, 0, 0), (27940, 0, 0), (27569, 0, 0), (27672, 0, 0), (26971,
  0, 0), (27754, 0, 0), (28003, 0, 0), (28188, 0, 0), (27879, 0, 0), (27156, 0, 0)]

theorem chunk2608 : resEqT (outerT3 2 1 1 10 915138191 915106042044724630 915108619603425080
  20634585625 20634585656 gs2608)
    915553665 915520471320740099 915523049487613106 20635039523 20635039556 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
