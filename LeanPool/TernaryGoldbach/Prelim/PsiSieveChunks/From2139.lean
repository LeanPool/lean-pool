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

/-- Prime counts and logarithm checkpoints from `722340718` through `722760120`. -/
def gs2139 : List (ℕ × ℕ × ℕ) := [(25064, 20398042189, 20398042194), (25798, 0, 0), (26118, 0, 0),
  (25898, 0, 0), (25746, 0, 0), (25464, 0, 0), (25482, 0, 0), (25404, 0, 0), (25788, 0, 0), (25192,
  0, 0), (23856, 0, 0), (23570, 0, 0), (23050, 0, 0), (23024, 0, 0), (22600, 0, 0), (23478, 0, 0),
  (23870, 0, 0)]

theorem chunk2139 : resEqT (outerT3 2 1 1 10 722340718 722315918795725194 722318236346647275
  20398007473 20398007514 gs2139)
    722760120 722736612942477671 722738931199451558 20398587922 20398587961 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
