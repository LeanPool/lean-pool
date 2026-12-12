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

/-- Prime counts and logarithm checkpoints from `692674902` through `693079758`. -/
def gs2067 : List (ℕ × ℕ × ℕ) := [(22500, 20356103810, 20356103815), (21838, 0, 0), (22500, 0, 0),
  (22740, 0, 0), (22508, 0, 0), (22962, 0, 0), (23052, 0, 0), (23814, 0, 0), (23820, 0, 0), (23746,
  0, 0), (23910, 0, 0), (24270, 0, 0), (24356, 0, 0), (25492, 0, 0), (25670, 0, 0), (25926, 0, 0),
  (25752, 0, 0)]

theorem chunk2067 : resEqT (outerT3 2 1 1 10 692674902 692652292789658439 692654561217633940
  20356071311 20356071351 gs2067)
    693079758 693054350968662563 693056620077579961 20356655623 20356655663 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
