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

/-- Prime counts and logarithm checkpoints from `709156756` through `709557808`. -/
def gs2107 : List (ℕ × ℕ × ℕ) := [(22160, 20379618400, 20379618405), (22182, 0, 0), (21934, 0, 0),
  (20874, 0, 0), (20622, 0, 0), (21248, 0, 0), (21054, 0, 0), (20638, 0, 0), (20160, 0, 0), (20750,
  0, 0), (20572, 0, 0), (21272, 0, 0), (21186, 0, 0), (21564, 0, 0), (21766, 0, 0), (21404, 0, 0),
  (20818, 0, 0), (20580, 0, 0), (20268, 0, 0)]

theorem chunk2107 : resEqT (outerT3 2 1 1 10 709156756 709134512831431338 709136808191306426
  20379587136 20379587174 gs2107)
    709557808 709537891293765377 709540187243432466 20380152510 20380152549 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
