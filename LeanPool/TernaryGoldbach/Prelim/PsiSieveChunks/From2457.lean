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

/-- Prime counts and logarithm checkpoints from `853176360` through `853589958`. -/
def gs2457 : List (ℕ × ℕ × ℕ) := [(29110, 20564510953, 20564510958), (28766, 0, 0), (28744, 0, 0),
  (29616, 0, 0), (29036, 0, 0), (27790, 0, 0), (27476, 0, 0), (27292, 0, 0), (26220, 0, 0), (26822,
  0, 0), (26950, 0, 0), (26700, 0, 0), (26738, 0, 0), (26236, 0, 0), (26102, 0, 0)]

theorem chunk2457 : resEqT (outerT3 2 1 1 10 853176360 853147288232765961 853149789090520179
  20564476819 20564476854 gs2457)
    853589958 853564258149163007 853566759663477064 20564961479 20564961512 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
