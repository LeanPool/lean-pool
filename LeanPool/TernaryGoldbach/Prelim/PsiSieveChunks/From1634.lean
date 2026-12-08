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

/-- Prime counts and logarithm checkpoints from `515674746` through `515967272`. -/
def gs1634 : List (ℕ × ℕ × ℕ) := [(7964, 20061002229, 20061002234), (8045, 0, 0), (8185, 0, 0),
  (8226, 0, 0), (7764, 0, 0), (7523, 0, 0), (7804, 0, 0), (8205, 0, 0), (8326, 0, 0), (8246, 0, 0),
  (7904, 0, 0), (7985, 0, 0), (7062, 0, 0), (7182, 0, 0), (6801, 0, 0), (6781, 0, 0), (6640, 0, 0),
  (6882, 0, 0), (6861, 0, 0), (7323, 0, 0), (7804, 0, 0), (7924, 0, 0), (7704, 0, 0), (7483, 0, 0),
  (7022, 0, 0), (6942, 0, 0), (7142, 0, 0), (7202, 0, 0), (6962, 0, 0), (7102, 0, 0), (6801, 0, 0),
  (7122, 0, 0), (6942, 0, 0), (6881, 0, 0), (7002, 0, 0), (6781, 0, 0), (6861, 0, 0), (6460, 0, 0),
  (6380, 0, 0), (6300, 0, 0)]

theorem chunk1634 : resEqT (outerT3 2 1 1 10 515674746 515637293896382248 515639275917312835
  20060986761 20060986813 gs1634)
    515967272 515928021715616988 515930003943588945 20061553869 20061553923 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
