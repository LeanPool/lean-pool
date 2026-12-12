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

/-- Prime counts and logarithm checkpoints from `208509595` through `208912654`. -/
def gs875 : List (ℕ × ℕ × ℕ) := [(10958, 19155548167, 19155548172), (10632, 0, 0), (10287, 0, 0),
  (10785, 0, 0), (10709, 0, 0), (10536, 0, 0), (10250, 0, 0), (10536, 0, 0), (10326, 0, 0), (10345,
  0, 0), (10421, 0, 0), (10441, 0, 0), (10632, 0, 0), (10709, 0, 0), (11188, 0, 0), (11226, 0, 0),
  (10767, 0, 0), (10613, 0, 0), (10556, 0, 0), (10096, 0, 0), (10116, 0, 0), (10000, 0, 0), (10767,
  0, 0), (10977, 0, 0), (10882, 0, 0), (11035, 0, 0), (11073, 0, 0), (11208, 0, 0), (11955, 0, 0),
  (11859, 0, 0), (11897, 0, 0), (11782, 0, 0), (11591, 0, 0), (11687, 0, 0), (11284, 0, 0), (11438,
  0, 0), (11495, 0, 0)]

theorem chunk875 : resEqT (outerT3 2 1 1 10 208509595 208491673468594193 208492949542165410
  19155495546 19155495692 gs875)
    208912654 208894916446387016 208896193622433968 19157426731 19157426870 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
