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

/-- Prime counts and logarithm checkpoints from `675406889` through `675818934`. -/
def gs2025 : List (ℕ × ℕ × ℕ) := [(25597, 20330863761, 20330863766), (25821, 0, 0), (25150, 0, 0),
  (25435, 0, 0), (24642, 0, 0), (25903, 0, 0), (26126, 0, 0), (25873, 0, 0), (25852, 0, 0), (26030,
  0, 0), (26148, 0, 0), (26022, 0, 0), (26306, 0, 0), (25903, 0, 0), (26228, 0, 0), (25009, 0, 0)]

theorem chunk2025 : resEqT (outerT3 2 1 1 10 675406889 675380509281513698 675382749349839570
  20330825844 20330825886 gs2025)
    675818934 675791766991415778 675794007831333255 20331435730 20331435769 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
