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

/-- Prime counts and logarithm checkpoints from `965069790` through `965489664`. -/
def gs2729 : List (ℕ × ℕ × ℕ) := [(29088, 20687741116, 20687741121), (29005, 0, 0), (29481, 0, 0),
  (29088, 0, 0), (29316, 0, 0), (28777, 0, 0), (29668, 0, 0), (30164, 0, 0), (30805, 0, 0), (30433,
  0, 0), (31467, 0, 0), (30826, 0, 0), (30971, 0, 0), (30785, 0, 0)]

theorem chunk2729 : resEqT (outerT3 2 1 1 10 965069790 965036747447259862 965039387952587259
  20687710963 20687710994 gs2729)
    965489664 965458863625206081 965461504765266843 20688145941 20688145971 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
