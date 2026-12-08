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

/-- Prime counts and logarithm checkpoints from `855219898` through `855628012`. -/
def gs2462 : List (ℕ × ℕ × ℕ) := [(25214, 20566898664, 20566898669), (24990, 0, 0), (25606, 0, 0),
  (25700, 0, 0), (26608, 0, 0), (26544, 0, 0), (26532, 0, 0), (25746, 0, 0), (25854, 0, 0), (26010,
  0, 0), (25316, 0, 0), (25444, 0, 0), (24864, 0, 0), (24504, 0, 0), (24222, 0, 0), (24960, 0, 0)]

theorem chunk2462 : resEqT (outerT3 2 1 1 10 855219898 855195010679070317 855197514597854405
  20566869171 20566869202 gs2462)
    855628012 855603452584725580 855605957096348989 20567346258 20567346290 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
