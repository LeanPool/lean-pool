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

/-- Prime counts and logarithm checkpoints from `774702699` through `775110338`. -/
def gs2267 : List (ℕ × ℕ × ℕ) := [(14614, 20468008761, 20468008766), (14820, 0, 0), (14819, 0, 0),
  (15065, 0, 0), (14697, 0, 0), (14676, 0, 0), (14512, 0, 0), (14779, 0, 0), (15147, 0, 0), (15638,
  0, 0), (15966, 0, 0), (16129, 0, 0), (16375, 0, 0), (15987, 0, 0), (15720, 0, 0), (15392, 0, 0),
  (15721, 0, 0), (15310, 0, 0), (15864, 0, 0), (16068, 0, 0), (16355, 0, 0), (16375, 0, 0), (16601,
  0, 0), (16600, 0, 0), (16887, 0, 0), (17522, 0, 0)]

theorem chunk2267 : resEqT (outerT3 2 1 1 10 774702699 774661646960899861 774664033181144422
  20467989879 20467989920 gs2267)
    775110338 775072137577161217 775074524204685189 20468515928 20468515972 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
