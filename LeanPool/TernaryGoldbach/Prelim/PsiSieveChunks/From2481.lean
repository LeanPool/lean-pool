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

/-- Prime counts and logarithm checkpoints from `863070594` through `863475959`. -/
def gs2481 : List (ℕ × ℕ × ℕ) := [(25392, 20576036464, 20576036469), (25494, 0, 0), (25495, 0, 0),
  (25844, 0, 0), (26421, 0, 0), (26338, 0, 0), (26153, 0, 0), (26874, 0, 0), (26091, 0, 0), (25639,
  0, 0), (24590, 0, 0), (23910, 0, 0), (23808, 0, 0), (24055, 0, 0), (24836, 0, 0), (24425, 0, 0)]

theorem chunk2481 : resEqT (outerT3 2 1 1 10 863070594 863037230230717399 863039745796805373
  20576007031 20576007063 gs2481)
    863475959 863441944036215800 863444460180602265 20576476596 20576476631 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
