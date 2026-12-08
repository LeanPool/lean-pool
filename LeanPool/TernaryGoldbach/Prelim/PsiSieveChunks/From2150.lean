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

/-- Prime counts and logarithm checkpoints from `726890340` through `727301520`. -/
def gs2150 : List (ℕ × ℕ × ℕ) := [(26532, 20404322683, 20404322688), (26646, 0, 0), (27100, 0, 0),
  (26870, 0, 0), (26272, 0, 0), (26312, 0, 0), (26278, 0, 0), (25958, 0, 0), (25630, 0, 0), (25308,
  0, 0), (25182, 0, 0), (25122, 0, 0), (24428, 0, 0), (24622, 0, 0), (24470, 0, 0), (24450, 0, 0)]

theorem chunk2150 : resEqT (outerT3 2 1 1 10 726890340 726863902014064946 726866226879253336
  20404286167 20404286204 gs2150)
    727301520 727277441059519155 727279766642260251 20404851678 20404851715 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
