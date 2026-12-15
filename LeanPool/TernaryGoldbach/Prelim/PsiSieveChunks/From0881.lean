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

/-- Prime counts and logarithm checkpoints from `210939443` through `211342918`. -/
def gs881 : List (ℕ × ℕ × ℕ) := [(11520, 19167136259, 19167136264), (12000, 0, 0), (11213, 0, 0),
  (11195, 0, 0), (11501, 0, 0), (11597, 0, 0), (11443, 0, 0), (11042, 0, 0), (11137, 0, 0), (11060,
  0, 0), (10677, 0, 0), (10371, 0, 0), (10197, 0, 0), (10409, 0, 0), (10122, 0, 0), (10370, 0, 0),
  (10811, 0, 0), (10735, 0, 0), (11578, 0, 0), (11176, 0, 0), (11080, 0, 0), (11080, 0, 0), (11425,
  0, 0), (11751, 0, 0), (11559, 0, 0), (11444, 0, 0), (11368, 0, 0), (10965, 0, 0), (11234, 0, 0),
  (11329, 0, 0), (11483, 0, 0), (11732, 0, 0), (11866, 0, 0), (11560, 0, 0), (11732, 0, 0), (11713,
  0, 0)]

theorem chunk881 : resEqT (outerT3 2 1 1 10 210939443 210921916127733004 210923199460285680
  19167081580 19167081723 gs881)
    211342918 211325651982221104 211326936435992536 19168992504 19168992646 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
