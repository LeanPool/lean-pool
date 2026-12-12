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

/-- Prime counts and logarithm checkpoints from `887372366` through `887788106`. -/
def gs2540 : List (ℕ × ℕ × ℕ) := [(18729, 20603796359, 20603796364), (18400, 0, 0), (18998, 0, 0),
  (19821, 0, 0), (20481, 0, 0), (19883, 0, 0), (19925, 0, 0), (19966, 0, 0), (20110, 0, 0), (20069,
  0, 0), (20172, 0, 0), (19533, 0, 0), (20090, 0, 0), (19739, 0, 0), (19039, 0, 0), (19224, 0, 0),
  (19925, 0, 0), (19678, 0, 0), (19863, 0, 0), (20749, 0, 0), (21346, 0, 0)]

theorem chunk2540 : resEqT (outerT3 2 1 1 10 887372366 887331518385466879 887334068793346493
  20603775242 20603775272 gs2540)
    887788106 887749614719919740 887752165581169225 20604243635 20604243668 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
