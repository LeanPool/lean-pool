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

/-- Prime counts and logarithm checkpoints from `831227080` through `831650694`. -/
def gs2404 : List (ℕ × ℕ × ℕ) := [(28112, 20538447393, 20538447398), (27576, 0, 0), (26932, 0, 0),
  (26888, 0, 0), (27712, 0, 0), (27798, 0, 0), (27942, 0, 0), (28532, 0, 0), (28834, 0, 0), (28830,
  0, 0), (29186, 0, 0), (28883, 0, 0), (28303, 0, 0), (29020, 0, 0), (29066, 0, 0)]

theorem chunk2404 : resEqT (outerT3 2 1 1 10 831227080 831199375537435626 831201843043486983
  20538413560 20538413596 gs2404)
    831650694 831621547503978571 831624015708944840 20538923055 20538923089 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
