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

/-- Prime counts and logarithm checkpoints from `875025966` through `875426476`. -/
def gs2510 : List (ℕ × ℕ × ℕ) := [(27750, 20589795830, 20589795835), (28500, 0, 0), (27952, 0, 0),
  (27932, 0, 0), (27636, 0, 0), (27954, 0, 0), (28620, 0, 0), (29380, 0, 0), (29666, 0, 0), (28726,
  0, 0), (29084, 0, 0), (28714, 0, 0), (28782, 0, 0), (29814, 0, 0)]

theorem chunk2510 : resEqT (outerT3 2 1 1 10 875025966 874999035260223897 875001569601217876
  20589764103 20589764137 gs2510)
    875426476 875397080686534187 875399615660013566 20590221713 20590221745 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
