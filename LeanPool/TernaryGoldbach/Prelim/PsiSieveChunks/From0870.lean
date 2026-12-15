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

/-- Prime counts and logarithm checkpoints from `206483443` through `206885148`. -/
def gs870 : List (ℕ × ℕ × ℕ) := [(11086, 19145784474, 19145784479), (11354, 0, 0), (11316, 0, 0),
  (11067, 0, 0), (10780, 0, 0), (10876, 0, 0), (10971, 0, 0), (11067, 0, 0), (11125, 0, 0), (11354,
  0, 0), (11049, 0, 0), (10684, 0, 0), (10570, 0, 0), (10799, 0, 0), (10359, 0, 0), (10761, 0, 0),
  (10933, 0, 0), (10551, 0, 0), (10914, 0, 0), (10589, 0, 0), (10302, 0, 0), (10627, 0, 0), (10819,
  0, 0), (11163, 0, 0), (11565, 0, 0), (11279, 0, 0), (11412, 0, 0), (11719, 0, 0), (11527, 0, 0),
  (11585, 0, 0), (11719, 0, 0), (12006, 0, 0), (11968, 0, 0), (11949, 0, 0), (11815, 0, 0), (12045,
  0, 0)]

theorem chunk870 : resEqT (outerT3 2 1 1 10 206483443 206465790416260096 206467060296488469
  19145730718 19145730861 gs870)
    206885148 206868157832879215 206869428851043327 19147674286 19147674429 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
