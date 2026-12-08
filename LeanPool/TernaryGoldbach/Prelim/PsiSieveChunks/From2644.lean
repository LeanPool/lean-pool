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

/-- Prime counts and logarithm checkpoints from `930092499` through `930498655`. -/
def gs2644 : List (ℕ × ℕ × ℕ) := [(22365, 20650818644, 20650818649), (22655, 0, 0), (22324, 0, 0),
  (22139, 0, 0), (21870, 0, 0), (21167, 0, 0), (21044, 0, 0), (20714, 0, 0), (20631, 0, 0), (20115,
  0, 0), (20672, 0, 0), (20755, 0, 0), (21457, 0, 0), (21643, 0, 0), (20838, 0, 0), (20961, 0, 0),
  (21313, 0, 0), (21767, 0, 0), (21726, 0, 0)]

theorem chunk2644 : resEqT (outerT3 2 1 1 10 930092499 930053869839435354 930056469301616140
  20650794585 20650794616 gs2644)
    930498655 930459600080328423 930462199994723094 20651231171 20651231206 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
