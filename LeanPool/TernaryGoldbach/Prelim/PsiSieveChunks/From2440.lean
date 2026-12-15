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

/-- Prime counts and logarithm checkpoints from `846104770` through `846528426`. -/
def gs2440 : List (ℕ × ℕ × ℕ) := [(24518, 20556182726, 20556182731), (24724, 0, 0), (24680, 0, 0),
  (24486, 0, 0), (25752, 0, 0), (25488, 0, 0), (25390, 0, 0), (24512, 0, 0), (24832, 0, 0), (24728,
  0, 0), (24598, 0, 0), (24854, 0, 0), (25284, 0, 0), (25080, 0, 0), (24966, 0, 0), (25326, 0, 0),
  (24438, 0, 0)]

theorem chunk2440 : resEqT (outerT3 2 1 1 10 846104770 846080814259590078 846083304359835760
  20556153737 20556153772 gs2440)
    846528426 846504399230909241 846506889938383862 20556654322 20556654358 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
