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

/-- Prime counts and logarithm checkpoints from `374529769` through `374934139`. -/
def gs1288 : List (ℕ × ℕ × ℕ) := [(10720, 19741210467, 19741210472), (11055, 0, 0), (11036, 0, 0),
  (11135, 0, 0), (10977, 0, 0), (11194, 0, 0), (11549, 0, 0), (11608, 0, 0), (11984, 0, 0), (11668,
  0, 0), (11786, 0, 0), (11155, 0, 0), (11431, 0, 0), (11095, 0, 0), (11372, 0, 0), (11766, 0, 0),
  (11885, 0, 0), (11945, 0, 0), (11608, 0, 0), (11945, 0, 0), (11865, 0, 0), (11490, 0, 0), (11333,
  0, 0), (11273, 0, 0), (11194, 0, 0), (11747, 0, 0), (11649, 0, 0), (11253, 0, 0), (11510, 0, 0),
  (11826, 0, 0), (12281, 0, 0), (11964, 0, 0), (12083, 0, 0), (11984, 0, 0), (12004, 0, 0)]

theorem chunk1288 : resEqT (outerT3 2 1 1 10 374529769 374501783826625475 374503474108282230
  19741181812 19741181882 gs1288)
    374934139 374907317937438629 374909008853662537 19742260902 19742260974 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
