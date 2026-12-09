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

/-- Prime counts and logarithm checkpoints from `272742784` through `273152923`. -/
def gs1037 : List (ℕ × ℕ × ℕ) := [(13325, 19424088578, 19424088583), (12899, 0, 0), (12276, 0, 0),
  (12763, 0, 0), (12549, 0, 0), (12432, 0, 0), (12452, 0, 0), (12393, 0, 0), (12588, 0, 0), (12782,
  0, 0), (12665, 0, 0), (12763, 0, 0), (12568, 0, 0), (12549, 0, 0), (12433, 0, 0), (12141, 0, 0),
  (12297, 0, 0), (12277, 0, 0), (12141, 0, 0), (11772, 0, 0), (11947, 0, 0), (11948, 0, 0), (12180,
  0, 0), (12199, 0, 0), (12006, 0, 0), (12238, 0, 0), (12530, 0, 0), (12356, 0, 0), (12530, 0, 0),
  (12491, 0, 0), (12821, 0, 0), (12686, 0, 0), (12142, 0, 0)]

theorem chunk1037 : resEqT (outerT3 2 1 1 10 272742784 272723079818744866 272724532421865625
  19424039672 19424039780 gs1037)
    273152923 273131912940440422 273133366503425401 19425542305 19425542408 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
