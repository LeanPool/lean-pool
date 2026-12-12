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

/-- Prime counts and logarithm checkpoints from `950198437` through `950602532`. -/
def gs2693 : List (ℕ × ℕ × ℕ) := [(21086, 20672203590, 20672203595), (21003, 0, 0), (21232, 0, 0),
  (20879, 0, 0), (20590, 0, 0), (20487, 0, 0), (20053, 0, 0), (20487, 0, 0), (20549, 0, 0), (21107,
  0, 0), (20756, 0, 0), (20301, 0, 0), (19908, 0, 0), (20012, 0, 0), (19577, 0, 0), (19329, 0, 0),
  (19206, 0, 0), (18978, 0, 0), (19474, 0, 0), (19081, 0, 0)]

theorem chunk2693 : resEqT (outerT3 2 1 1 10 950198437 950157872769009670 950160494856904034
  20672181385 20672181419 gs2693)
    950602532 950560240039541380 950562862542056263 20672606568 20672606600 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
