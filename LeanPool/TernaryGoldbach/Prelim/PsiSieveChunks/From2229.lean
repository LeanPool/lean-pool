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

/-- Prime counts and logarithm checkpoints from `759422820` through `759837895`. -/
def gs2229 : List (ℕ × ℕ × ℕ) := [(16503, 20448090984, 20448090989), (16379, 0, 0), (16400, 0, 0),
  (17034, 0, 0), (16380, 0, 0), (17136, 0, 0), (17095, 0, 0), (16973, 0, 0), (16706, 0, 0), (16994,
  0, 0), (16441, 0, 0), (16584, 0, 0), (16461, 0, 0), (16482, 0, 0), (16196, 0, 0), (16768, 0, 0),
  (16462, 0, 0), (15827, 0, 0), (16176, 0, 0), (16809, 0, 0), (16584, 0, 0), (16728, 0, 0), (16748,
  0, 0), (16564, 0, 0), (16645, 0, 0)]

theorem chunk2229 : resEqT (outerT3 2 1 1 10 759422820 759384207867464020 759386579519999728
  20448069231 20448069280 gs2229)
    759837895 759798940920919733 759801313017305047 20448615650 20448615696 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
