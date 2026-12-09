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

/-- Prime counts and logarithm checkpoints from `996604736` through `997005743`. -/
def gs2805 : List (ℕ × ℕ × ℕ) := [(30687, 20719895585, 20719895590), (30790, 0, 0), (30314, 0, 0),
  (30356, 0, 0), (30998, 0, 0), (31288, 0, 0), (31185, 0, 0), (31478, 0, 0), (32135, 0, 0), (30977,
  0, 0), (30087, 0, 0), (30294, 0, 0), (30418, 0, 0)]

theorem chunk2805 : resEqT (outerT3 2 1 1 10 996604736 996572285008239229 996574967981058635
  20719864780 20719864810 gs2805)
    997005743 996973570224773196 996976253797346449 20720267073 20720267102 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
