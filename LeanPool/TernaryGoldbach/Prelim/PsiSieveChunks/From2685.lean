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

/-- Prime counts and logarithm checkpoints from `946954313` through `947363427`. -/
def gs2685 : List (ℕ × ℕ × ℕ) := [(18458, 20668780895, 20668780900), (18561, 0, 0), (17982, 0, 0),
  (18582, 0, 0), (19595, 0, 0), (19532, 0, 0), (19988, 0, 0), (20504, 0, 0), (20422, 0, 0), (21041,
  0, 0), (19926, 0, 0), (20773, 0, 0), (20504, 0, 0), (21786, 0, 0), (21455, 0, 0), (22013, 0, 0),
  (22117, 0, 0), (21600, 0, 0), (21827, 0, 0), (22448, 0, 0)]

theorem chunk2685 : resEqT (outerT3 2 1 1 10 946954313 946911225952312568 946913844349678107
  20668761391 20668761422 gs2685)
    947363427 947324398590466721 947327017421537800 20669193329 20669193361 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
