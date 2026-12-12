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

/-- Prime counts and logarithm checkpoints from `916389076` through `916809226`. -/
def gs2611 : List (ℕ × ℕ × ℕ) := [(29996, 20635984318, 20635984323), (30666, 0, 0), (30327, 0, 0),
  (29944, 0, 0), (30119, 0, 0), (30354, 0, 0), (30638, 0, 0), (29779, 0, 0), (29799, 0, 0), (29119,
  0, 0), (29243, 0, 0), (30212, 0, 0), (30048, 0, 0), (29906, 0, 0)]

theorem chunk2611 : resEqT (outerT3 2 1 1 10 916389076 916359819468122145 916362398915834039
  20635951573 20635951604 gs2611)
    916809226 916779765435029400 916782345549440165 20636409950 20636409982 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
