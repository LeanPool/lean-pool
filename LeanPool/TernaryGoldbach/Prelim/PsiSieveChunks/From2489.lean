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

/-- Prime counts and logarithm checkpoints from `866347482` through `866758540`. -/
def gs2489 : List (ℕ × ℕ × ℕ) := [(25911, 20579826541, 20579826546), (25767, 0, 0), (25396, 0, 0),
  (26343, 0, 0), (25973, 0, 0), (26199, 0, 0), (25623, 0, 0), (25458, 0, 0), (25562, 0, 0), (25355,
  0, 0), (24944, 0, 0), (25314, 0, 0), (25644, 0, 0), (25952, 0, 0), (25706, 0, 0), (25911, 0, 0)]

theorem chunk2489 : resEqT (outerT3 2 1 1 10 866347482 866314525971704952 866317046545556437
  20579796620 20579796652 gs2489)
    866758540 866725776498586058 866728297665328080 20580270979 20580271014 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
