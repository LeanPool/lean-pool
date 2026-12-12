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

/-- Prime counts and logarithm checkpoints from `271510324` through `271922076`. -/
def gs1034 : List (ℕ × ℕ × ℕ) := [(11031, 19419551347, 19419551352), (10662, 0, 0), (10332, 0, 0),
  (10137, 0, 0), (10118, 0, 0), (10274, 0, 0), (10856, 0, 0), (10701, 0, 0), (10895, 0, 0), (11031,
  0, 0), (11731, 0, 0), (11497, 0, 0), (11614, 0, 0), (11536, 0, 0), (11536, 0, 0), (11381, 0, 0),
  (11459, 0, 0), (11866, 0, 0), (11867, 0, 0), (11963, 0, 0), (12274, 0, 0), (12527, 0, 0), (12411,
  0, 0), (12080, 0, 0), (12372, 0, 0), (12682, 0, 0), (12682, 0, 0), (12741, 0, 0), (12391, 0, 0),
  (12469, 0, 0), (12546, 0, 0), (13091, 0, 0), (12993, 0, 0), (13071, 0, 0), (12935, 0, 0)]

theorem chunk1034 : resEqT (outerT3 2 1 1 10 271510324 271488400037153918 271489849799562865
  19419510671 19419510773 gs1034)
    271922076 271901915357700183 271903366048145827 19421026046 19421026151 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
