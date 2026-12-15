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

/-- Prime counts and logarithm checkpoints from `798064660` through `798480316`. -/
def gs2324 : List (ℕ × ℕ × ℕ) := [(27206, 20497734267, 20497734272), (27226, 0, 0), (27908, 0, 0),
  (28512, 0, 0), (28060, 0, 0), (27584, 0, 0), (26442, 0, 0), (25674, 0, 0), (25270, 0, 0), (25010,
  0, 0), (24424, 0, 0), (24224, 0, 0), (23818, 0, 0), (24378, 0, 0), (24822, 0, 0), (25098, 0, 0)]

theorem chunk2324 : resEqT (outerT3 2 1 1 10 798064660 798037844485484722 798040259529810060
  20497700164 20497700198 gs2324)
    798480316 798455613085773629 798458028795927268 20498220855 20498220892 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
