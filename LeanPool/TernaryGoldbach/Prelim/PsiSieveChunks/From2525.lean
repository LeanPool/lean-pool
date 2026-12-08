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

/-- Prime counts and logarithm checkpoints from `881224092` through `881626036`. -/
def gs2525 : List (ℕ × ℕ × ℕ) := [(22431, 20596847964, 20596847969), (22039, 0, 0), (22307, 0, 0),
  (22184, 0, 0), (22328, 0, 0), (21607, 0, 0), (22698, 0, 0), (22369, 0, 0), (21690, 0, 0), (22225,
  0, 0), (22039, 0, 0), (22040, 0, 0), (21669, 0, 0), (22493, 0, 0), (22657, 0, 0), (22987, 0, 0),
  (23317, 0, 0), (22864, 0, 0)]

theorem chunk2525 : resEqT (outerT3 2 1 1 10 881224092 881187152612840884 881189695642825712
  20596822496 20596822529 gs2525)
    881626036 881590236657835436 881592780184101086 20597278511 20597278545 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
