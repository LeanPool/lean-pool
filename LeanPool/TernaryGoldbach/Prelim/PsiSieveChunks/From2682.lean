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

/-- Prime counts and logarithm checkpoints from `945737977` through `946144523`. -/
def gs2682 : List (ℕ × ℕ × ℕ) := [(18953, 20667496146, 20667496151), (18994, 0, 0), (18952, 0, 0),
  (19470, 0, 0), (19263, 0, 0), (18766, 0, 0), (19532, 0, 0), (19635, 0, 0), (19779, 0, 0), (19449,
  0, 0), (18974, 0, 0), (18994, 0, 0), (18994, 0, 0), (19284, 0, 0), (19697, 0, 0), (19407, 0, 0),
  (19677, 0, 0), (19283, 0, 0), (19429, 0, 0), (19759, 0, 0), (20255, 0, 0)]

theorem chunk2682 : resEqT (outerT3 2 1 1 10 945737977 945695424529720630 945698041703766170
  20667476095 20667476126 gs2682)
    946144523 946102784517289567 946105402095174990 20667905869 20667905906 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
