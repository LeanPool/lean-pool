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

/-- Prime counts and logarithm checkpoints from `987086333` through `987495397`. -/
def gs2782 : List (ℕ × ℕ × ℕ) := [(29720, 20710298170, 20710298175), (29327, 0, 0), (30196, 0, 0),
  (29762, 0, 0), (29513, 0, 0), (29845, 0, 0), (29389, 0, 0), (29948, 0, 0), (29058, 0, 0), (28540,
  0, 0), (28374, 0, 0), (28706, 0, 0), (28416, 0, 0), (28270, 0, 0)]

theorem chunk2782 : resEqT (outerT3 2 1 1 10 987086333 987053217492456709 987055887120696958
  20710268048 20710268078 gs2782)
    987495397 987460840771172947 987463510982465814 20710682378 20710682409 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
