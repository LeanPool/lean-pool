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

/-- Prime counts and logarithm checkpoints from `796832388` through `797238742`. -/
def gs2321 : List (ℕ × ℕ × ℕ) := [(24022, 20496185055, 20496185060), (24514, 0, 0), (24802, 0, 0),
  (25108, 0, 0), (25150, 0, 0), (24801, 0, 0), (24884, 0, 0), (24760, 0, 0), (24597, 0, 0), (25334,
  0, 0), (26175, 0, 0), (26585, 0, 0), (25929, 0, 0), (26380, 0, 0), (26605, 0, 0), (26708, 0, 0)]

theorem chunk2321 : resEqT (outerT3 2 1 1 10 796832388 796799954078178932 796802367088935572
  20496154893 20496154931 gs2321)
    797238742 797209246567303580 797211660215384792 20496664723 20496664758 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
