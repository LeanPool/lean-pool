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

/-- Prime counts and logarithm checkpoints from `974285520` through `974690705`. -/
def gs2751 : List (ℕ × ℕ × ℕ) := [(27466, 20697243148, 20697243153), (28045, 0, 0), (27384, 0, 0),
  (27507, 0, 0), (26928, 0, 0), (27322, 0, 0), (27176, 0, 0), (26804, 0, 0), (26970, 0, 0), (26576,
  0, 0), (26411, 0, 0), (27073, 0, 0), (26618, 0, 0), (26680, 0, 0), (26225, 0, 0)]

theorem chunk2751 : resEqT (outerT3 2 1 1 10 974285520 974250559253133284 974253213143761184
  20697214946 20697214973 gs2751)
    974690705 974654696860513032 974657351292861144 20697630736 20697630769 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
