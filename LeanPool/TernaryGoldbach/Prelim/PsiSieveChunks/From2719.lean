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

/-- Prime counts and logarithm checkpoints from `960892881` through `961315253`. -/
def gs2719 : List (ℕ × ℕ × ℕ) := [(29455, 20683404145, 20683404150), (29785, 0, 0), (29785, 0, 0),
  (30012, 0, 0), (30323, 0, 0), (29868, 0, 0), (30158, 0, 0), (30219, 0, 0), (29868, 0, 0), (30034,
  0, 0), (30116, 0, 0), (30923, 0, 0), (31399, 0, 0), (30427, 0, 0)]

theorem chunk2719 : resEqT (outerT3 2 1 1 10 960892881 960860339458136240 960862973695545285
  20683373478 20683373507 gs2719)
    961315253 961284001174344974 961286636055184026 20683812944 20683812975 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
