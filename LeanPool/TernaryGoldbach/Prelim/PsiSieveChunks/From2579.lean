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

/-- Prime counts and logarithm checkpoints from `903271270` through `903678150`. -/
def gs2579 : List (ℕ × ℕ × ℕ) := [(12229, 20621547012, 20621547017), (12353, 0, 0), (12744, 0, 0),
  (13095, 0, 0), (13364, 0, 0), (13425, 0, 0), (13260, 0, 0), (13363, 0, 0), (13879, 0, 0), (14064,
  0, 0), (13487, 0, 0), (14023, 0, 0), (14354, 0, 0), (14456, 0, 0), (14250, 0, 0), (14601, 0, 0),
  (14023, 0, 0), (14168, 0, 0), (13714, 0, 0), (13590, 0, 0), (13508, 0, 0), (13425, 0, 0), (12683,
  0, 0), (13157, 0, 0), (13734, 0, 0), (14024, 0, 0), (13776, 0, 0), (13281, 0, 0), (13404, 0, 0),
  (13446, 0, 0)]

theorem chunk2579 : resEqT (outerT3 2 1 1 10 903271270 903223390496342499 903225955793988199
  20621533454 20621533500 gs2579)
    903678150 903631391825056101 903633957420538765 20621983806 20621983847 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
