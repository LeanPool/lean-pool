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

/-- Prime counts and logarithm checkpoints from `983349706` through `983759359`. -/
def gs2773 : List (ℕ × ℕ × ℕ) := [(24000, 20706499772, 20706499777), (24683, 0, 0), (24330, 0, 0),
  (24352, 0, 0), (25056, 0, 0), (24144, 0, 0), (24559, 0, 0), (24497, 0, 0), (23917, 0, 0), (23855,
  0, 0), (23917, 0, 0), (24062, 0, 0), (23730, 0, 0), (23214, 0, 0), (23854, 0, 0), (23856, 0, 0),
  (23627, 0, 0)]

theorem chunk2773 : resEqT (outerT3 2 1 1 10 983349706 983310989334740664 983313653939685586
  20706475355 20706475383 gs2773)
    983759359 983720091033872797 983722756123293084 20706891856 20706891886 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
