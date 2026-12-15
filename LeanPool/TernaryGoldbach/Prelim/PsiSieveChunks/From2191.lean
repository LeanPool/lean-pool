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

/-- Prime counts and logarithm checkpoints from `743855606` through `744275694`. -/
def gs2191 : List (ℕ × ℕ × ℕ) := [(25944, 20427392371, 20427392376), (25862, 0, 0), (25371, 0, 0),
  (25944, 0, 0), (26026, 0, 0), (26740, 0, 0), (26291, 0, 0), (26128, 0, 0), (26087, 0, 0), (26087,
  0, 0), (25944, 0, 0), (26292, 0, 0), (26026, 0, 0), (27088, 0, 0), (27088, 0, 0), (27170, 0, 0)]

theorem chunk2191 : resEqT (outerT3 2 1 1 10 743855606 743827002626538056 743829354550474632
  20427357477 20427357515 gs2191)
    744275694 744247811643647723 744250164295124924 20427922061 20427922101 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
