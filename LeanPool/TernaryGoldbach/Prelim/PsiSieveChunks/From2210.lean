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

/-- Prime counts and logarithm checkpoints from `751659897` through `752065279`. -/
def gs2210 : List (ℕ × ℕ × ℕ) := [(14940, 20437814388, 20437814393), (15268, 0, 0), (15697, 0, 0),
  (15758, 0, 0), (16494, 0, 0), (16555, 0, 0), (16617, 0, 0), (16800, 0, 0), (16924, 0, 0), (17291,
  0, 0), (17638, 0, 0), (17721, 0, 0), (17700, 0, 0), (17168, 0, 0), (17230, 0, 0), (17291, 0, 0),
  (16965, 0, 0), (17332, 0, 0), (17087, 0, 0), (17434, 0, 0), (17169, 0, 0), (17250, 0, 0), (17353,
  0, 0), (17700, 0, 0)]

theorem chunk2210 : resEqT (outerT3 2 1 1 10 751659897 751620005047117439 751622367797444502
  20437794493 20437794534 gs2210)
    752065279 752028275575495621 752030638775778532 20438333664 20438333706 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
