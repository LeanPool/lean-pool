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

/-- Prime counts and logarithm checkpoints from `810021826` through `810442656`. -/
def gs2353 : List (ℕ × ℕ × ℕ) := [(27096, 20512605199, 20512605204), (26568, 0, 0), (26640, 0, 0),
  (26450, 0, 0), (25630, 0, 0), (25230, 0, 0), (24708, 0, 0), (24614, 0, 0), (23956, 0, 0), (23864,
  0, 0), (23598, 0, 0), (24156, 0, 0), (23832, 0, 0), (23398, 0, 0), (23622, 0, 0), (23894, 0, 0),
  (23574, 0, 0)]

theorem chunk2353 : resEqT (outerT3 2 1 1 10 810021826 809996421579177313 809998855475338430
  20512571732 20512571767 gs2353)
    810442656 810419477904202265 810421912432284997 20513091128 20513091163 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
