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

/-- Prime counts and logarithm checkpoints from `987495397` through `987922510`. -/
def gs2783 : List (ℕ × ℕ × ℕ) := [(28292, 20710711041, 20710711046), (27608, 0, 0), (28851, 0, 0),
  (27505, 0, 0), (27940, 0, 0), (27256, 0, 0), (27443, 0, 0), (27753, 0, 0), (28251, 0, 0), (28727,
  0, 0), (28975, 0, 0), (29535, 0, 0), (29328, 0, 0), (29866, 0, 0), (29783, 0, 0)]

theorem chunk2783 : resEqT (outerT3 2 1 1 10 987495397 987460840771172947 987463510982465814
  20710682378 20710682409 gs2783)
    987922510 987888437686763840 987891108493962392 20711114808 20711114836 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
