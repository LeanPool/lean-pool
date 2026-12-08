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

/-- Prime counts and logarithm checkpoints from `765135150` through `765544445`. -/
def gs2243 : List (ℕ × ℕ × ℕ) := [(11988, 20455578708, 20455578713), (11680, 0, 0), (12254, 0, 0),
  (12478, 0, 0), (11967, 0, 0), (11844, 0, 0), (12254, 0, 0), (11926, 0, 0), (11864, 0, 0), (12254,
  0, 0), (12151, 0, 0), (12335, 0, 0), (12294, 0, 0), (11865, 0, 0), (11640, 0, 0), (11087, 0, 0),
  (10290, 0, 0), (10187, 0, 0), (10065, 0, 0), (10597, 0, 0), (10432, 0, 0), (10617, 0, 0), (11129,
  0, 0), (11496, 0, 0), (11149, 0, 0), (10576, 0, 0), (10229, 0, 0), (10228, 0, 0), (10413, 0, 0),
  (10310, 0, 0), (9962, 0, 0), (9779, 0, 0), (10023, 0, 0), (9840, 0, 0), (9594, 0, 0), (10167, 0,
  0), (10331, 0, 0)]

theorem chunk2243 : resEqT (outerT3 2 1 1 10 765135150 765091816056242017 765094193922735268
  20455563020 20455563066 gs2243)
    765544445 765498702826861707 765501080983201266 20456097807 20456097856 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
