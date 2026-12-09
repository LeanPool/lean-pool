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

/-- Prime counts and logarithm checkpoints from `720662736` through `721080090`. -/
def gs2135 : List (ℕ × ℕ × ℕ) := [(25642, 20395717391, 20395717396), (25182, 0, 0), (26148, 0, 0),
  (26048, 0, 0), (26940, 0, 0), (26902, 0, 0), (26292, 0, 0), (25716, 0, 0), (25952, 0, 0), (25828,
  0, 0), (25770, 0, 0), (25982, 0, 0), (25774, 0, 0), (26684, 0, 0), (26494, 0, 0), (26000, 0, 0)]

theorem chunk2135 : resEqT (outerT3 2 1 1 10 720662736 720638238843938910 720640553403583106
  20395681794 20395681834 gs2135)
    721080090 721054459078934472 721056774377553082 20396260752 20396260788 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
