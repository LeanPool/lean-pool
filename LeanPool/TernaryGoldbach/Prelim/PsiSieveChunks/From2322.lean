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

/-- Prime counts and logarithm checkpoints from `797238742` through `797649350`. -/
def gs2322 : List (ℕ × ℕ × ℕ) := [(26975, 20496698575, 20496698580), (26790, 0, 0), (26380, 0, 0),
  (27282, 0, 0), (27262, 0, 0), (27159, 0, 0), (27610, 0, 0), (27508, 0, 0), (27733, 0, 0), (27816,
  0, 0), (28041, 0, 0), (27836, 0, 0), (27385, 0, 0), (27118, 0, 0), (27713, 0, 0)]

theorem chunk2322 : resEqT (outerT3 2 1 1 10 797238742 797209246567303580 797211660215384792
  20496664723 20496664758 gs2322)
    797649350 797620947404740860 797623361742826144 20497179630 20497179664 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
