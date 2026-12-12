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

/-- Prime counts and logarithm checkpoints from `868422626` through `868826960`. -/
def gs2494 : List (ℕ × ℕ × ℕ) := [(28672, 20582222064, 20582222069), (28734, 0, 0), (28610, 0, 0),
  (29228, 0, 0), (29701, 0, 0), (28693, 0, 0), (28569, 0, 0), (29022, 0, 0), (28858, 0, 0), (28425,
  0, 0), (28879, 0, 0), (28528, 0, 0), (29125, 0, 0), (29290, 0, 0)]

theorem chunk2494 : resEqT (outerT3 2 1 1 10 868422626 868392360744120790 868394884548415693
  20582189034 20582189067 gs2494)
    868826960 868796496263069243 868799020720589959 20582654522 20582654555 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
