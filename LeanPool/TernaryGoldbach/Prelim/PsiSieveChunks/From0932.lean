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

/-- Prime counts and logarithm checkpoints from `230624041` through `231029449`. -/
def gs932 : List (ℕ × ℕ × ℕ) := [(11092, 19256347506, 19256347511), (11786, 0, 0), (11862, 0, 0),
  (11979, 0, 0), (12074, 0, 0), (12113, 0, 0), (12229, 0, 0), (12133, 0, 0), (11882, 0, 0), (11632,
  0, 0), (11997, 0, 0), (12075, 0, 0), (11959, 0, 0), (12826, 0, 0), (12884, 0, 0), (12865, 0, 0),
  (12479, 0, 0), (12229, 0, 0), (12306, 0, 0), (12749, 0, 0), (12981, 0, 0), (11998, 0, 0), (11844,
  0, 0), (12403, 0, 0), (12402, 0, 0), (12422, 0, 0), (12615, 0, 0), (12903, 0, 0), (12519, 0, 0),
  (12633, 0, 0), (12577, 0, 0), (12191, 0, 0), (12769, 0, 0)]

theorem chunk932 : resEqT (outerT3 2 1 1 10 230624041 230604761020085164 230606094401254113
  19256299355 19256299475 gs932)
    231029449 231011529775634435 231012864283102608 19258055683 19258055810 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
