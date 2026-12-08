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

/-- Prime counts and logarithm checkpoints from `834974992` through `835377712`. -/
def gs2413 : List (ℕ × ℕ × ℕ) := [(26666, 20542944266, 20542944271), (26602, 0, 0), (26846, 0, 0),
  (27034, 0, 0), (27300, 0, 0), (27720, 0, 0), (28140, 0, 0), (27602, 0, 0), (27094, 0, 0), (26420,
  0, 0), (26176, 0, 0), (26264, 0, 0), (26266, 0, 0), (26496, 0, 0), (26094, 0, 0)]

theorem chunk2413 : resEqT (outerT3 2 1 1 10 834974992 834948906777943148 834951380376852653
  20542912315 20542912348 gs2413)
    835377712 835352024775990749 835354499006345131 20543394514 20543394548 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
