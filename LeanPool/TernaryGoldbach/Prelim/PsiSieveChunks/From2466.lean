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

/-- Prime counts and logarithm checkpoints from `856870740` through `857297862`. -/
def gs2466 : List (ℕ × ℕ × ℕ) := [(25540, 20568827440, 20568827445), (25418, 0, 0), (25954, 0, 0),
  (25410, 0, 0), (26138, 0, 0), (25756, 0, 0), (26300, 0, 0), (26542, 0, 0), (26990, 0, 0), (27022,
  0, 0), (27686, 0, 0), (26886, 0, 0), (27640, 0, 0), (27938, 0, 0), (27600, 0, 0), (28302, 0, 0)]

theorem chunk2466 : resEqT (outerT3 2 1 1 10 856870740 856846010067089944 856848516335218537
  20568797621 20568797654 gs2466)
    857297862 857269978936467036 857272485847634727 20569295962 20569295997 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
