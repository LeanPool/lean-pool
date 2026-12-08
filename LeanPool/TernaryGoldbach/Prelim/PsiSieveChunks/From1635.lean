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

/-- Prime counts and logarithm checkpoints from `515967272` through `516220984`. -/
def gs1635 : List (ℕ × ℕ × ℕ) := [(6179, 20061565868, 20061565873), (6019, 0, 0), (6179, 0, 0),
  (5959, 0, 0), (5978, 0, 0), (5858, 0, 0), (5959, 0, 0), (5658, 0, 0), (5958, 0, 0), (6460, 0, 0),
  (6541, 0, 0), (6199, 0, 0), (6460, 0, 0), (6480, 0, 0), (6481, 0, 0), (6741, 0, 0), (6440, 0, 0),
  (6139, 0, 0), (6300, 0, 0), (5898, 0, 0), (5898, 0, 0), (5879, 0, 0), (6039, 0, 0), (6059, 0, 0),
  (5938, 0, 0), (6019, 0, 0), (5658, 0, 0), (6018, 0, 0), (5959, 0, 0), (6220, 0, 0), (6821, 0, 0),
  (6922, 0, 0), (7082, 0, 0), (6921, 0, 0), (7042, 0, 0), (6882, 0, 0), (6942, 0, 0), (7142, 0, 0),
  (6942, 0, 0), (7443, 0, 0)]

theorem chunk1635 : resEqT (outerT3 2 1 1 10 515967272 515928021715616988 515930003943588945
  20061553869 20061553923 gs1635)
    516220984 516183287990334756 516185270375806473 20062045473 20062045521 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
