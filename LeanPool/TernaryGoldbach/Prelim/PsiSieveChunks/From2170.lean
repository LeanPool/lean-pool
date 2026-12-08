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

/-- Prime counts and logarithm checkpoints from `735179029` through `735599815`. -/
def gs2170 : List (ℕ × ℕ × ℕ) := [(23029, 20415655926, 20415655931), (22581, 0, 0), (23397, 0, 0),
  (22520, 0, 0), (23050, 0, 0), (22540, 0, 0), (23315, 0, 0), (22499, 0, 0), (22846, 0, 0), (22397,
  0, 0), (21765, 0, 0), (21764, 0, 0), (21805, 0, 0), (21315, 0, 0), (21233, 0, 0), (20785, 0, 0),
  (20988, 0, 0), (21540, 0, 0), (21417, 0, 0)]

theorem chunk2170 : resEqT (outerT3 2 1 1 10 735179029 735147830568459096 735150168827653967
  20415624584 20415624622 gs2170)
    735599815 735567601809616259 735569940689061949 20416196781 20416196820 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
