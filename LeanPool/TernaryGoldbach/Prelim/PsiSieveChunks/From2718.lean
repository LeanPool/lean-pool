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

/-- Prime counts and logarithm checkpoints from `960467313` through `960892881`. -/
def gs2718 : List (ℕ × ℕ × ℕ) := [(30467, 20682962226, 20682962231), (30880, 0, 0), (30798, 0, 0),
  (31460, 0, 0), (30902, 0, 0), (30260, 0, 0), (30364, 0, 0), (30488, 0, 0), (30529, 0, 0), (30240,
  0, 0), (29391, 0, 0), (30199, 0, 0), (29743, 0, 0), (29847, 0, 0)]

theorem chunk2718 : resEqT (outerT3 2 1 1 10 960467313 960435797413588577 960438431001035059
  20682930493 20682930524 gs2718)
    960892881 960860339458136240 960862973695545285 20683373478 20683373507 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
