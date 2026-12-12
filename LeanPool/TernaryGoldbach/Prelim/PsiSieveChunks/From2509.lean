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

/-- Prime counts and logarithm checkpoints from `874603215` through `875025966`. -/
def gs2509 : List (ℕ × ℕ × ℕ) := [(29083, 20589314123, 20589314128), (29400, 0, 0), (28718, 0, 0),
  (29992, 0, 0), (29573, 0, 0), (28995, 0, 0), (28590, 0, 0), (28180, 0, 0), (26636, 0, 0), (27196,
  0, 0), (27252, 0, 0), (27476, 0, 0), (27096, 0, 0), (27220, 0, 0), (27344, 0, 0)]

theorem chunk2509 : resEqT (outerT3 2 1 1 10 874603215 874573717834421634 874576251508737361
  20589280857 20589280891 gs2509)
    875025966 874999035260223897 875001569601217876 20589764103 20589764137 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
