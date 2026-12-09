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

/-- Prime counts and logarithm checkpoints from `819149950` through `819571420`. -/
def gs2375 : List (ℕ × ℕ × ℕ) := [(25850, 20523809268, 20523809273), (26392, 0, 0), (25968, 0, 0),
  (26400, 0, 0), (25710, 0, 0), (25878, 0, 0), (26660, 0, 0), (26794, 0, 0), (27060, 0, 0), (27428,
  0, 0), (26802, 0, 0), (26208, 0, 0), (26566, 0, 0), (26040, 0, 0), (25986, 0, 0), (25728, 0, 0)]

theorem chunk2375 : resEqT (outerT3 2 1 1 10 819149950 819125365683881863 819127813705529653
  20523777694 20523777731 gs2375)
    819571420 819546087570262522 819548536251506680 20524292085 20524292120 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
