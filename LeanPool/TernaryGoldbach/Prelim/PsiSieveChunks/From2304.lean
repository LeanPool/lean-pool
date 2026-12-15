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

/-- Prime counts and logarithm checkpoints from `789817258` through `790237534`. -/
def gs2304 : List (ℕ × ℕ × ℕ) := [(23787, 20487342272, 20487342277), (23889, 0, 0), (24319, 0, 0),
  (24996, 0, 0), (24995, 0, 0), (24033, 0, 0), (24033, 0, 0), (24586, 0, 0), (25262, 0, 0), (25118,
  0, 0), (25631, 0, 0), (25508, 0, 0), (25201, 0, 0), (24852, 0, 0), (24914, 0, 0), (24525, 0, 0),
  (24627, 0, 0)]

theorem chunk2304 : resEqT (outerT3 2 1 1 10 789817258 789784838175677907 789787240448478987
  20487312140 20487312176 gs2304)
    790237534 790205878057728019 790208280974243236 20487844115 20487844152 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
