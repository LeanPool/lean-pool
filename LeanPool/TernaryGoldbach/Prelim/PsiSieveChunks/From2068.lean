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

/-- Prime counts and logarithm checkpoints from `693079758` through `693491988`. -/
def gs2068 : List (ℕ × ℕ × ℕ) := [(25488, 20356692413, 20356692418), (25896, 0, 0), (26170, 0, 0),
  (26478, 0, 0), (26130, 0, 0), (26732, 0, 0), (26270, 0, 0), (26342, 0, 0), (26160, 0, 0), (25407,
  0, 0), (25426, 0, 0), (25325, 0, 0), (24837, 0, 0), (24877, 0, 0), (25427, 0, 0), (25265, 0, 0)]

theorem chunk2068 : resEqT (outerT3 2 1 1 10 693079758 693054350968662563 693056620077579961
  20356655623 20356655663 gs2068)
    693491988 693464604273544848 693466874132123703 20357250224 20357250264 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
