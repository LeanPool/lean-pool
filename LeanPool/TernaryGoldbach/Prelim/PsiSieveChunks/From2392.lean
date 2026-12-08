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

/-- Prime counts and logarithm checkpoints from `826205535` through `826629190`. -/
def gs2392 : List (ℕ × ℕ × ℕ) := [(28417, 20532388524, 20532388529), (28808, 0, 0), (28459, 0, 0),
  (28438, 0, 0), (28726, 0, 0), (28215, 0, 0), (28702, 0, 0), (28686, 0, 0), (28200, 0, 0), (28050,
  0, 0), (27836, 0, 0), (28104, 0, 0), (27234, 0, 0), (27558, 0, 0), (28222, 0, 0)]

theorem chunk2392 : resEqT (outerT3 2 1 1 10 826205535 826176465208736059 826178924380398455
  20532354117 20532354150 gs2392)
    826629190 826601366687558657 826603826566977459 20532866756 20532866791 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
