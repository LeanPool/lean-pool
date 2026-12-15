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

/-- Prime counts and logarithm checkpoints from `702191350` through `702611490`. -/
def gs2090 : List (ℕ × ℕ × ℕ) := [(23000, 20369749255, 20369749260), (22980, 0, 0), (22732, 0, 0),
  (22416, 0, 0), (22692, 0, 0), (22230, 0, 0), (21956, 0, 0), (22174, 0, 0), (21690, 0, 0), (22172,
  0, 0), (22864, 0, 0), (22434, 0, 0), (22368, 0, 0), (21752, 0, 0), (21642, 0, 0), (21730, 0, 0),
  (21276, 0, 0), (21060, 0, 0), (20972, 0, 0)]

theorem chunk2090 : resEqT (outerT3 2 1 1 10 702191350 702168524136367071 702170808366030969
  20369716483 20369716523 gs2090)
    702611490 702590875716357491 702593160599646760 20370314630 20370314672 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
