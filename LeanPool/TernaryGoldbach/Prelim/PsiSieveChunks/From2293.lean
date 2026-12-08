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

/-- Prime counts and logarithm checkpoints from `785317819` through `785720731`. -/
def gs2293 : List (ℕ × ℕ × ℕ) := [(20359, 20481624980, 20481624985), (20462, 0, 0), (20277, 0, 0),
  (20360, 0, 0), (19643, 0, 0), (18741, 0, 0), (18741, 0, 0), (18066, 0, 0), (18434, 0, 0), (18639,
  0, 0), (18762, 0, 0), (18066, 0, 0), (17943, 0, 0), (18578, 0, 0), (18987, 0, 0), (19315, 0, 0),
  (19131, 0, 0), (19254, 0, 0), (19376, 0, 0), (19807, 0, 0), (19971, 0, 0)]

theorem chunk2293 : resEqT (outerT3 2 1 1 10 785317819 785282131475216541 785284527946671530
  20481599041 20481599078 gs2293)
    785720731 785684784058412971 785687181011122694 20482111965 20482112004 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
