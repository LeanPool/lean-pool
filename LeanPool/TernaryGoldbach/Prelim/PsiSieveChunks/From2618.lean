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

/-- Prime counts and logarithm checkpoints from `919288678` through `919712355`. -/
def gs2618 : List (ℕ × ℕ × ℕ) := [(28236, 20639141465, 20639141470), (28544, 0, 0), (28298, 0, 0),
  (28503, 0, 0), (28112, 0, 0), (27286, 0, 0), (27492, 0, 0), (27926, 0, 0), (27658, 0, 0), (27451,
  0, 0), (27905, 0, 0), (28752, 0, 0), (28793, 0, 0), (29330, 0, 0), (29391, 0, 0)]

theorem chunk2618 : resEqT (outerT3 2 1 1 10 919288678 919256274565638602 919258858297422680
  20639110737 20639110769 gs2618)
    919712355 919680619110289742 919683203474256816 20639571506 20639571537 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
