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

/-- Prime counts and logarithm checkpoints from `517807559` through `518213742`. -/
def gs1640 : List (ℕ × ℕ × ℕ) := [(11398, 20065136233, 20065136238), (12059, 0, 0), (12281, 0, 0),
  (12240, 0, 0), (11919, 0, 0), (11618, 0, 0), (12401, 0, 0), (12381, 0, 0), (11939, 0, 0), (12160,
  0, 0), (12763, 0, 0), (12240, 0, 0), (13043, 0, 0), (13424, 0, 0), (13224, 0, 0), (13143, 0, 0),
  (12843, 0, 0), (12983, 0, 0), (13665, 0, 0), (12863, 0, 0), (12782, 0, 0), (12682, 0, 0), (12321,
  0, 0), (13003, 0, 0), (13144, 0, 0), (13083, 0, 0), (13645, 0, 0), (13987, 0, 0), (12903, 0, 0),
  (12782, 0, 0), (12783, 0, 0), (12481, 0, 0)]

theorem chunk1640 : resEqT (outerT3 2 1 1 10 517807559 517773446244791924 517775430201909618
  20065114198 20065114252 gs1640)
    518213742 518180655349325863 518182639804967994 20065898320 20065898371 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
