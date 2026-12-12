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

/-- Prime counts and logarithm checkpoints from `942448510` through `942859678`. -/
def gs2674 : List (ℕ × ℕ × ℕ) := [(18515, 20664011487, 20664011492), (18392, 0, 0), (18784, 0, 0),
  (18929, 0, 0), (19136, 0, 0), (19962, 0, 0), (19879, 0, 0), (19880, 0, 0), (20602, 0, 0), (20397,
  0, 0), (20003, 0, 0), (20211, 0, 0), (19941, 0, 0), (20210, 0, 0), (19281, 0, 0), (20603, 0, 0),
  (20520, 0, 0), (19673, 0, 0), (18991, 0, 0), (18702, 0, 0), (18557, 0, 0)]

theorem chunk2674 : resEqT (outerT3 2 1 1 10 942448510 942405627279936182 942408241172365081
  20663991827 20663991863 gs2674)
    942859678 942817030808217215 942819645114959785 20664428008 20664428043 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
