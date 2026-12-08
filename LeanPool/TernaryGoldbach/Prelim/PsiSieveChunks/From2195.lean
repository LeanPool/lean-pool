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

/-- Prime counts and logarithm checkpoints from `745520032` through `745939615`. -/
def gs2195 : List (ℕ × ℕ × ℕ) := [(25231, 20429626403, 20429626408), (25089, 0, 0), (24966, 0, 0),
  (24863, 0, 0), (24129, 0, 0), (24435, 0, 0), (24026, 0, 0), (24557, 0, 0), (24538, 0, 0), (24230,
  0, 0), (24415, 0, 0), (24844, 0, 0), (24925, 0, 0), (24415, 0, 0), (24844, 0, 0), (25027, 0, 0),
  (25049, 0, 0)]

theorem chunk2195 : resEqT (outerT3 2 1 1 10 745520032 745490655336350648 745493010108417835
  20429592544 20429592581 gs2195)
    745939615 745909099675104101 745911455125540316 20430155191 20430155228 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
