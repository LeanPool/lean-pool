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

/-- Prime counts and logarithm checkpoints from `957154332` through `957567463`. -/
def gs2710 : List (ℕ × ℕ × ℕ) := [(21424, 20679497583, 20679497588), (22025, 0, 0), (21735, 0, 0),
  (21879, 0, 0), (22686, 0, 0), (22563, 0, 0), (21962, 0, 0), (22293, 0, 0), (22955, 0, 0), (23287,
  0, 0), (23244, 0, 0), (23803, 0, 0), (23886, 0, 0), (24010, 0, 0), (23824, 0, 0), (23948, 0, 0),
  (23390, 0, 0), (24217, 0, 0)]

theorem chunk2710 : resEqT (outerT3 2 1 1 10 957154332 957113881104243664 957116510428925992
  20679475186 20679475219 gs2710)
    957567463 957529625363659862 957532255171285274 20679906718 20679906751 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
