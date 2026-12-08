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

/-- Prime counts and logarithm checkpoints from `226704857` through `227108807`. -/
def gs922 : List (ℕ × ℕ × ℕ) := [(11563, 19239210541, 19239210546), (11544, 0, 0), (11391, 0, 0),
  (11852, 0, 0), (11775, 0, 0), (11891, 0, 0), (12275, 0, 0), (12295, 0, 0), (11891, 0, 0), (11776,
  0, 0), (11621, 0, 0), (11487, 0, 0), (11718, 0, 0), (11756, 0, 0), (11910, 0, 0), (12353, 0, 0),
  (12276, 0, 0), (12545, 0, 0), (12392, 0, 0), (11852, 0, 0), (11603, 0, 0), (11410, 0, 0), (11776,
  0, 0), (11603, 0, 0), (11506, 0, 0), (11526, 0, 0), (11199, 0, 0), (12006, 0, 0), (12219, 0, 0),
  (12219, 0, 0), (12507, 0, 0), (12084, 0, 0), (12065, 0, 0), (12064, 0, 0)]

theorem chunk922 : resEqT (outerT3 2 1 1 10 226704857 226686307257316712 226687631420889993
  19239159477 19239159602 gs922)
    227108807 227090828751987768 227092154018469177 19240939720 19240939851 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
