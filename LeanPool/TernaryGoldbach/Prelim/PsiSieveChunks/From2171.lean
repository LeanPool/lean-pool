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

/-- Prime counts and logarithm checkpoints from `735599815` through `736005076`. -/
def gs2171 : List (ℕ × ℕ × ℕ) := [(22030, 20416226745, 20416226750), (22826, 0, 0), (23031, 0, 0),
  (22969, 0, 0), (22173, 0, 0), (22377, 0, 0), (22683, 0, 0), (22561, 0, 0), (22745, 0, 0), (22806,
  0, 0), (22990, 0, 0), (22479, 0, 0), (22582, 0, 0), (22316, 0, 0), (22071, 0, 0), (21663, 0, 0),
  (22255, 0, 0), (22704, 0, 0)]

theorem chunk2171 : resEqT (outerT3 2 1 1 10 735599815 735567601809616259 735569940689061949
  20416196781 20416196820 gs2171)
    736005076 735973889302003422 735976228790848783 20416747556 20416747593 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
