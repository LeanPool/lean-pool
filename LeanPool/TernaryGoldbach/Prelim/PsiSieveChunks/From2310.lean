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

/-- Prime counts and logarithm checkpoints from `792312150` through `792714212`. -/
def gs2310 : List (ℕ × ℕ × ℕ) := [(24610, 20490497059, 20490497064), (25040, 0, 0), (25881, 0, 0),
  (25778, 0, 0), (25368, 0, 0), (23996, 0, 0), (24364, 0, 0), (24405, 0, 0), (25286, 0, 0), (25205,
  0, 0), (25286, 0, 0), (25000, 0, 0), (25348, 0, 0), (25655, 0, 0), (25656, 0, 0), (25184, 0, 0)]

theorem chunk2310 : resEqT (outerT3 2 1 1 10 792312150 792280464691326237 792282870932972054
  20490465981 20490466019 gs2310)
    792714212 792683270942716253 792685677808214497 20490973309 20490973345 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
