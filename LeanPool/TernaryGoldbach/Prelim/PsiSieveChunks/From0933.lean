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

/-- Prime counts and logarithm checkpoints from `231029449` through `231433391`. -/
def gs933 : List (ℕ × ℕ × ℕ) := [(12480, 19258109760, 19258109765), (12595, 0, 0), (12654, 0, 0),
  (12018, 0, 0), (11998, 0, 0), (12384, 0, 0), (12230, 0, 0), (12345, 0, 0), (12654, 0, 0), (12538,
  0, 0), (12269, 0, 0), (12750, 0, 0), (12018, 0, 0), (12076, 0, 0), (12018, 0, 0), (11922, 0, 0),
  (12307, 0, 0), (12616, 0, 0), (12731, 0, 0), (12711, 0, 0), (12481, 0, 0), (12442, 0, 0), (12404,
  0, 0), (12654, 0, 0), (12789, 0, 0), (12866, 0, 0), (13290, 0, 0), (13001, 0, 0), (13348, 0, 0),
  (13405, 0, 0), (13618, 0, 0), (14330, 0, 0)]

theorem chunk933 : resEqT (outerT3 2 1 1 10 231029449 231011529775634435 231012864283102608
  19258055683 19258055810 gs933)
    231433391 231416871935389041 231418207594954481 19259802599 19259802724 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
