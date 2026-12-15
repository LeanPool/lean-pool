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

/-- Prime counts and logarithm checkpoints from `944498570` through `944903416`. -/
def gs2679 : List (ℕ × ℕ × ℕ) := [(21163, 20666187135, 20666187140), (21845, 0, 0), (20832, 0, 0),
  (21452, 0, 0), (21535, 0, 0), (20481, 0, 0), (19882, 0, 0), (20605, 0, 0), (20026, 0, 0), (19386,
  0, 0), (20129, 0, 0), (20192, 0, 0), (20109, 0, 0), (20109, 0, 0), (19386, 0, 0), (19262, 0, 0),
  (19199, 0, 0), (19014, 0, 0), (20109, 0, 0), (20130, 0, 0)]

theorem chunk2679 : resEqT (outerT3 2 1 1 10 944498570 944458267918595862 944460883843561476
  20666164713 20666164746 gs2679)
    944903416 944862171429708574 944864787774316977 20666593256 20666593295 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
