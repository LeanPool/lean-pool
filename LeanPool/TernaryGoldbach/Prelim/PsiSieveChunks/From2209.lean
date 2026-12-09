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

/-- Prime counts and logarithm checkpoints from `751256691` through `751659897`. -/
def gs2209 : List (ℕ × ℕ × ℕ) := [(16003, 20437279249, 20437279254), (16085, 0, 0), (16125, 0, 0),
  (17557, 0, 0), (17474, 0, 0), (17209, 0, 0), (16759, 0, 0), (16433, 0, 0), (16922, 0, 0), (16821,
  0, 0), (16473, 0, 0), (16290, 0, 0), (15880, 0, 0), (15717, 0, 0), (15758, 0, 0), (16003, 0, 0),
  (15472, 0, 0), (16044, 0, 0), (15697, 0, 0), (15492, 0, 0), (15452, 0, 0), (15921, 0, 0), (15370,
  0, 0), (15022, 0, 0), (15227, 0, 0)]

theorem chunk2209 : resEqT (outerT3 2 1 1 10 751256691 751217876509575971 751220238836533398
  20437257930 20437257971 gs2209)
    751659897 751620005047117439 751622367797444502 20437794493 20437794534 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
