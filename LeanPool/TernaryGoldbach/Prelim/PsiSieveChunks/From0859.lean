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

/-- Prime counts and logarithm checkpoints from `202024748` through `202435463`. -/
def gs859 : List (ℕ × ℕ × ℕ) := [(12068, 19123960494, 19123960499), (11991, 0, 0), (11456, 0, 0),
  (11074, 0, 0), (11819, 0, 0), (11686, 0, 0), (11781, 0, 0), (11380, 0, 0), (11265, 0, 0), (10768,
  0, 0), (11284, 0, 0), (11590, 0, 0), (11514, 0, 0), (11438, 0, 0), (11590, 0, 0), (11609, 0, 0),
  (11170, 0, 0), (11017, 0, 0), (10940, 0, 0), (11093, 0, 0), (11208, 0, 0), (11266, 0, 0), (11112,
  0, 0), (11093, 0, 0), (11247, 0, 0), (11342, 0, 0), (11438, 0, 0), (11648, 0, 0), (11304, 0, 0),
  (11112, 0, 0), (11323, 0, 0), (11458, 0, 0), (11763, 0, 0), (11552, 0, 0), (11362, 0, 0), (11954,
  0, 0)]

theorem chunk859 : resEqT (outerT3 2 1 1 10 202024748 202008389165648407 202009646599186907
  19123900690 19123900834 gs859)
    202435463 202418656317146029 202419914962965594 19125931616 19125931768 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
