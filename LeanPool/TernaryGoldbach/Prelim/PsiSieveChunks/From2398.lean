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

/-- Prime counts and logarithm checkpoints from `828748759` through `829149328`. -/
def gs2398 : List (ℕ × ℕ × ℕ) := [(28689, 20535462216, 20535462221), (28525, 0, 0), (28243, 0, 0),
  (28780, 0, 0), (29209, 0, 0), (28566, 0, 0), (28155, 0, 0), (28936, 0, 0), (28935, 0, 0), (28608,
  0, 0), (28681, 0, 0), (28602, 0, 0), (28784, 0, 0), (27856, 0, 0)]

theorem chunk2398 : resEqT (outerT3 2 1 1 10 828748759 828719872951716646 828722336356891518
  20535427587 20535427620 gs2398)
    829149328 829121878884357262 829124342965572249 20535910809 20535910843 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
