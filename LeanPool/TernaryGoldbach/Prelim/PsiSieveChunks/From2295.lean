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

/-- Prime counts and logarithm checkpoints from `786141658` through `786544017`. -/
def gs2295 : List (ℕ × ℕ × ℕ) := [(21794, 20482675280, 20482675285), (21794, 0, 0), (21979, 0, 0),
  (21999, 0, 0), (22737, 0, 0), (21774, 0, 0), (22040, 0, 0), (22184, 0, 0), (21999, 0, 0), (22143,
  0, 0), (22389, 0, 0), (22388, 0, 0), (22696, 0, 0), (22983, 0, 0), (23003, 0, 0), (23044, 0, 0),
  (22963, 0, 0), (22450, 0, 0)]

theorem chunk2295 : resEqT (outerT3 2 1 1 10 786141658 786107376238045477 786109773743858088
  20482647543 20482647580 gs2295)
    786544017 786510438525961436 786512836591698566 20483159226 20483159263 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
