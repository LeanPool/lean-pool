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

/-- Prime counts and logarithm checkpoints from `788186578` through `788587431`. -/
def gs2300 : List (ℕ × ℕ × ℕ) := [(19339, 20485269927, 20485269932), (18970, 0, 0), (18785, 0, 0),
  (18970, 0, 0), (18294, 0, 0), (18520, 0, 0), (18683, 0, 0), (18622, 0, 0), (18478, 0, 0), (18622,
  0, 0), (18151, 0, 0), (18479, 0, 0), (18458, 0, 0), (18171, 0, 0), (18151, 0, 0), (17782, 0, 0),
  (17967, 0, 0), (17352, 0, 0), (17331, 0, 0), (17373, 0, 0), (17188, 0, 0), (17167, 0, 0)]

theorem chunk2300 : resEqT (outerT3 2 1 1 10 788186578 788149767726576775 788152167915585028
  20485245376 20485245413 gs2300)
    788587431 788548681640035051 788551082279987412 20485753821 20485753861 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
