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

/-- Prime counts and logarithm checkpoints from `957985255` through `958387256`. -/
def gs2712 : List (ℕ × ℕ × ℕ) := [(24280, 20680368286, 20680368291), (24651, 0, 0), (24177, 0, 0),
  (24155, 0, 0), (24300, 0, 0), (24549, 0, 0), (24383, 0, 0), (23825, 0, 0), (23369, 0, 0), (22832,
  0, 0), (23370, 0, 0), (23018, 0, 0), (22915, 0, 0), (23019, 0, 0), (22852, 0, 0), (23122, 0, 0),
  (23184, 0, 0)]

theorem chunk2712 : resEqT (outerT3 2 1 1 10 957985255 957947632458756699 957950262785553845
  20680342928 20680342960 gs2712)
    958387256 958348462693707383 958351093499497418 20680762472 20680762502 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
