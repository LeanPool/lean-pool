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

/-- Prime counts and logarithm checkpoints from `752065279` through `752485410`. -/
def gs2211 : List (ℕ × ℕ × ℕ) := [(17844, 20438357409, 20438357414), (17005, 0, 0), (17292, 0, 0),
  (17393, 0, 0), (17435, 0, 0), (17721, 0, 0), (18190, 0, 0), (18048, 0, 0), (18171, 0, 0), (17905,
  0, 0), (17373, 0, 0), (17394, 0, 0), (17312, 0, 0), (17537, 0, 0), (18068, 0, 0), (18048, 0, 0),
  (18600, 0, 0), (18804, 0, 0), (19050, 0, 0), (19949, 0, 0), (20256, 0, 0), (20500, 0, 0), (20236,
  0, 0)]

theorem chunk2211 : resEqT (outerT3 2 1 1 10 752065279 752028275575495621 752030638775778532
  20438333664 20438333706 gs2211)
    752485410 752450066988210536 752452430691540222 20438892145 20438892183 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
