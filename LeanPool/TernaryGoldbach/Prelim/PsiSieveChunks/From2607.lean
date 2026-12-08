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

/-- Prime counts and logarithm checkpoints from `914727802` through `915138191`. -/
def gs2607 : List (ℕ × ℕ × ℕ) := [(26722, 20634166305, 20634166310), (26599, 0, 0), (27093, 0, 0),
  (27321, 0, 0), (27094, 0, 0), (27588, 0, 0), (27527, 0, 0), (27135, 0, 0), (26970, 0, 0), (27755,
  0, 0), (27816, 0, 0), (27940, 0, 0), (27259, 0, 0), (27651, 0, 0), (27919, 0, 0)]

theorem chunk2607 : resEqT (outerT3 2 1 1 10 914727802 914694036047149484 914696613008330292
  20634137081 20634137110 gs2607)
    915138191 915106042044724630 915108619603425080 20634585625 20634585656 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
