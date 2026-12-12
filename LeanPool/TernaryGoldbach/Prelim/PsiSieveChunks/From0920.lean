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

/-- Prime counts and logarithm checkpoints from `225897490` through `226303002`. -/
def gs920 : List (ℕ × ℕ × ℕ) := [(11196, 19235641429, 19235641434), (11004, 0, 0), (11176, 0, 0),
  (11004, 0, 0), (10734, 0, 0), (10888, 0, 0), (10792, 0, 0), (10812, 0, 0), (10753, 0, 0), (10850,
  0, 0), (10581, 0, 0), (10773, 0, 0), (11157, 0, 0), (10889, 0, 0), (11004, 0, 0), (11388, 0, 0),
  (11100, 0, 0), (11370, 0, 0), (10984, 0, 0), (11312, 0, 0), (11793, 0, 0), (12351, 0, 0), (12062,
  0, 0), (11985, 0, 0), (11581, 0, 0), (11812, 0, 0), (11486, 0, 0), (11408, 0, 0), (11639, 0, 0),
  (11716, 0, 0), (11889, 0, 0), (11524, 0, 0), (11409, 0, 0), (10985, 0, 0), (11062, 0, 0), (11043,
  0, 0)]

theorem chunk920 : resEqT (outerT3 2 1 1 10 225897490 225878627010227935 225879949088933512
  19235591807 19235591931 gs920)
    226303002 226284054713206641 226285377844520494 19237385311 19237385440 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
