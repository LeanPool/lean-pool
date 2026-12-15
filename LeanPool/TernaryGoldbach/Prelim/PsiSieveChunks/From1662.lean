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

/-- Prime counts and logarithm checkpoints from `526687025` through `527089455`. -/
def gs1662 : List (ℕ × ℕ × ℕ) := [(12692, 20082141145, 20082141150), (12231, 0, 0), (11969, 0, 0),
  (12050, 0, 0), (12612, 0, 0), (12813, 0, 0), (12773, 0, 0), (12251, 0, 0), (11989, 0, 0), (12090,
  0, 0), (11769, 0, 0), (12472, 0, 0), (12130, 0, 0), (12110, 0, 0), (12271, 0, 0), (13115, 0, 0),
  (13415, 0, 0), (12874, 0, 0), (12532, 0, 0), (12472, 0, 0), (12512, 0, 0), (12190, 0, 0), (12251,
  0, 0), (12030, 0, 0), (12171, 0, 0), (11709, 0, 0), (11829, 0, 0), (12110, 0, 0), (12191, 0, 0),
  (11187, 0, 0), (11387, 0, 0), (11146, 0, 0), (11087, 0, 0)]

theorem chunk1662 : resEqT (outerT3 2 1 1 10 526687025 526653818293560014 526655812325003781
  20082117021 20082117078 gs1662)
    527089455 527054624565322954 527056619059932054 20082880809 20082880861 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
