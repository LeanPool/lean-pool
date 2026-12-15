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

/-- Prime counts and logarithm checkpoints from `897588661` through `898002674`. -/
def gs2565 : List (ℕ × ℕ × ℕ) := [(14803, 20615238949, 20615238954), (15297, 0, 0), (15358, 0, 0),
  (15627, 0, 0), (15174, 0, 0), (15070, 0, 0), (14761, 0, 0), (14967, 0, 0), (15215, 0, 0), (15070,
  0, 0), (15112, 0, 0), (15070, 0, 0), (15194, 0, 0), (15875, 0, 0), (16142, 0, 0), (16349, 0, 0),
  (15771, 0, 0), (15586, 0, 0), (15977, 0, 0), (15834, 0, 0), (15441, 0, 0), (15009, 0, 0), (15544,
  0, 0), (14968, 0, 0), (15235, 0, 0), (14741, 0, 0), (14823, 0, 0)]

theorem chunk2565 : resEqT (outerT3 2 1 1 10 897588661 897543544475100814 897546105331938558
  20615222445 20615222478 gs2565)
    898002674 897957832438653193 897960393639345429 20615683584 20615683623 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
