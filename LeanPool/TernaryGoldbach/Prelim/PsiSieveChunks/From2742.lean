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

/-- Prime counts and logarithm checkpoints from `970517308` through `970946730`. -/
def gs2742 : List (ℕ × ℕ × ℕ) := [(29960, 20693370662, 20693370667), (29952, 0, 0), (30490, 0, 0),
  (31128, 0, 0), (31538, 0, 0), (31239, 0, 0), (30835, 0, 0), (31130, 0, 0), (30316, 0, 0), (30842,
  0, 0), (30634, 0, 0), (30470, 0, 0), (30094, 0, 0), (30794, 0, 0)]

theorem chunk2742 : resEqT (outerT3 2 1 1 10 970517308 970487580788638769 970490229199620713
  20693339781 20693339811 gs2742)
    970946730 970916392437605596 970919041503824761 20693782147 20693782179 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
