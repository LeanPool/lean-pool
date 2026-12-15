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

/-- Prime counts and logarithm checkpoints from `842817658` through `843231666`. -/
def gs2432 : List (ℕ × ℕ × ℕ) := [(23532, 20552289109, 20552289114), (23220, 0, 0), (22796, 0, 0),
  (22600, 0, 0), (22716, 0, 0), (23046, 0, 0), (23082, 0, 0), (22922, 0, 0), (23878, 0, 0), (24186,
  0, 0), (23234, 0, 0), (22750, 0, 0), (23246, 0, 0), (22686, 0, 0), (22320, 0, 0), (22678, 0, 0),
  (22700, 0, 0), (22416, 0, 0)]

theorem chunk2432 : resEqT (outerT3 2 1 1 10 842817658 842793684836982628 842796170499086215
  20552261174 20552261208 gs2432)
    843231666 843209667289478153 843212153504364887 20552752270 20552752307 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
