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

/-- Prime counts and logarithm checkpoints from `731856354` through `732274128`. -/
def gs2162 : List (ℕ × ℕ × ℕ) := [(24943, 20411128894, 20411128899), (25453, 0, 0), (24862, 0, 0),
  (25678, 0, 0), (24719, 0, 0), (24801, 0, 0), (24045, 0, 0), (23454, 0, 0), (23678, 0, 0), (23412,
  0, 0), (23270, 0, 0), (24678, 0, 0), (24944, 0, 0), (24474, 0, 0), (24842, 0, 0), (24985, 0, 0),
  (25536, 0, 0)]

theorem chunk2162 : resEqT (outerT3 2 1 1 10 731856354 731827191615562859 731829524634968704
  20411094795 20411094836 gs2162)
    732274128 732244787706506588 732247121413548401 20411665474 20411665514 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
