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

/-- Prime counts and logarithm checkpoints from `949790442` through `950198437`. -/
def gs2692 : List (ℕ × ℕ × ℕ) := [(21644, 20671774716, 20671774721), (21851, 0, 0), (21871, 0, 0),
  (21520, 0, 0), (20942, 0, 0), (21106, 0, 0), (21128, 0, 0), (21561, 0, 0), (21561, 0, 0), (21624,
  0, 0), (21665, 0, 0), (21582, 0, 0), (21582, 0, 0), (22058, 0, 0), (21872, 0, 0), (21107, 0, 0),
  (21210, 0, 0), (20983, 0, 0), (21128, 0, 0)]

theorem chunk2692 : resEqT (outerT3 2 1 1 10 949790442 949750449202697096 949753070844640493
  20671751918 20671751945 gs2692)
    950198437 950157872769009670 950160494856904034 20672181385 20672181419 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
