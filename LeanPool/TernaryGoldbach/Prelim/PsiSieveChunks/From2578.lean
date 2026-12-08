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

/-- Prime counts and logarithm checkpoints from `902869018` through `903271270`. -/
def gs2578 : List (ℕ × ℕ × ℕ) := [(10970, 20621100196, 20621100201), (10868, 0, 0), (10950, 0, 0),
  (10971, 0, 0), (10868, 0, 0), (10971, 0, 0), (11094, 0, 0), (10785, 0, 0), (10414, 0, 0), (10476,
  0, 0), (9775, 0, 0), (10435, 0, 0), (10270, 0, 0), (10310, 0, 0), (10600, 0, 0), (10744, 0, 0),
  (10105, 0, 0), (9960, 0, 0), (9858, 0, 0), (10373, 0, 0), (10702, 0, 0), (10827, 0, 0), (11053, 0,
  0), (11342, 0, 0), (11404, 0, 0), (10827, 0, 0), (11033, 0, 0), (11466, 0, 0), (11569, 0, 0),
  (11878, 0, 0), (11383, 0, 0), (11446, 0, 0), (11012, 0, 0), (10806, 0, 0), (11239, 0, 0), (11528,
  0, 0), (11940, 0, 0)]

theorem chunk2578 : resEqT (outerT3 2 1 1 10 902869018 902819893411762728 902822458472869028
  20621088026 20621088070 gs2578)
    903271270 903223390496342499 903225955793988199 20621533454 20621533500 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
