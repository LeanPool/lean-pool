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

/-- Prime counts and logarithm checkpoints from `957567463` through `957985255`. -/
def gs2711 : List (ℕ × ℕ × ℕ) := [(24051, 20679931848, 20679931853), (24341, 0, 0), (23865, 0, 0),
  (24321, 0, 0), (24734, 0, 0), (24775, 0, 0), (24155, 0, 0), (24300, 0, 0), (24073, 0, 0), (24176,
  0, 0), (24362, 0, 0), (24548, 0, 0), (24941, 0, 0), (25437, 0, 0), (25334, 0, 0), (25727, 0, 0),
  (24652, 0, 0)]

theorem chunk2711 : resEqT (outerT3 2 1 1 10 957567463 957529625363659862 957532255171285274
  20679906718 20679906751 gs2711)
    957985255 957947632458756699 957950262785553845 20680342928 20680342960 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
