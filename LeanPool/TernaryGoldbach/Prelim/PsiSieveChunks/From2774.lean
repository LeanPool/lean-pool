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

/-- Prime counts and logarithm checkpoints from `983759359` through `984175874`. -/
def gs2774 : List (ℕ × ℕ × ℕ) := [(23461, 20706915717, 20706915722), (22903, 0, 0), (23524, 0, 0),
  (24600, 0, 0), (25139, 0, 0), (24912, 0, 0), (24911, 0, 0), (25657, 0, 0), (25781, 0, 0), (27334,
  0, 0), (27189, 0, 0), (27645, 0, 0), (27418, 0, 0), (28783, 0, 0), (28370, 0, 0), (28888, 0, 0)]

theorem chunk2774 : resEqT (outerT3 2 1 1 10 983759359 983720091033872797 983722756123293084
  20706891856 20706891886 gs2774)
    984175874 984141293946201579 984143959576697999 20707315157 20707315190 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
