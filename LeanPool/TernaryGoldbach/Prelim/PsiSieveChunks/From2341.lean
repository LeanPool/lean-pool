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

/-- Prime counts and logarithm checkpoints from `805078819` through `805501396`. -/
def gs2341 : List (ℕ × ℕ × ℕ) := [(28013, 20506485535, 20506485540), (28000, 0, 0), (27914, 0, 0),
  (28282, 0, 0), (28860, 0, 0), (28218, 0, 0), (27829, 0, 0), (27869, 0, 0), (28137, 0, 0), (28074,
  0, 0), (27891, 0, 0), (28341, 0, 0), (28034, 0, 0), (28119, 0, 0), (28996, 0, 0)]

theorem chunk2341 : resEqT (outerT3 2 1 1 10 805078819 805050084752164318 805052510770859651
  20506450726 20506450759 gs2341)
    805501396 805472809768227318 805475236508471522 20506975475 20506975511 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
