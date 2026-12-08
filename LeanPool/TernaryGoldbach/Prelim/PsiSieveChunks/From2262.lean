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

/-- Prime counts and logarithm checkpoints from `772673972` through `773075664`. -/
def gs2262 : List (ℕ × ℕ × ℕ) := [(20138, 20465393808, 20465393813), (19668, 0, 0), (20262, 0, 0),
  (19913, 0, 0), (19586, 0, 0), (19771, 0, 0), (20200, 0, 0), (20446, 0, 0), (20118, 0, 0), (20221,
  0, 0), (19545, 0, 0), (19505, 0, 0), (18951, 0, 0), (18297, 0, 0), (18645, 0, 0), (18011, 0, 0),
  (17990, 0, 0), (17662, 0, 0), (17643, 0, 0), (17601, 0, 0), (17519, 0, 0)]

theorem chunk2262 : resEqT (outerT3 2 1 1 10 772673972 772638516668592375 772640900763218997
  20465367727 20465367768 gs2262)
    773075664 773037330101978848 773039714680656267 20465887467 20465887503 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
