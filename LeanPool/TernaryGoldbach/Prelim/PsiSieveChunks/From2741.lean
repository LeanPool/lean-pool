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

/-- Prime counts and logarithm checkpoints from `970090465` through `970517308`. -/
def gs2741 : List (ℕ × ℕ × ℕ) := [(29964, 20692930773, 20692930778), (29778, 0, 0), (29385, 0, 0),
  (30585, 0, 0), (30854, 0, 0), (30006, 0, 0), (30730, 0, 0), (30772, 0, 0), (31185, 0, 0), (30648,
  0, 0), (31144, 0, 0), (31124, 0, 0), (30482, 0, 0), (30186, 0, 0)]

theorem chunk2741 : resEqT (outerT3 2 1 1 10 970090465 970058136788657633 970060784547054603
  20692899875 20692899905 gs2741)
    970517308 970487580788638769 970490229199620713 20693339781 20693339811 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
