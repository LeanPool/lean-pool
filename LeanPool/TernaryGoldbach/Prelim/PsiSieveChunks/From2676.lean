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

/-- Prime counts and logarithm checkpoints from `943261288` through `943679644`. -/
def gs2676 : List (ℕ × ℕ × ℕ) := [(17565, 20664872503, 20664872508), (17256, 0, 0), (17504, 0, 0),
  (17318, 0, 0), (17731, 0, 0), (17152, 0, 0), (17442, 0, 0), (16718, 0, 0), (17359, 0, 0), (17153,
  0, 0), (17276, 0, 0), (16740, 0, 0), (17152, 0, 0), (17050, 0, 0), (17483, 0, 0), (16532, 0, 0),
  (17112, 0, 0), (17194, 0, 0), (17483, 0, 0), (17876, 0, 0), (18020, 0, 0), (18166, 0, 0), (18330,
  0, 0), (18744, 0, 0)]

theorem chunk2676 : resEqT (outerT3 2 1 1 10 943261288 943217428702434305 943220043384729180
  20664853865 20664853902 gs2676)
    943679644 943637012225084141 943639627283195464 20665297289 20665297325 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
