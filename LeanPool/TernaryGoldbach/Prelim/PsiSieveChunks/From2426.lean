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

/-- Prime counts and logarithm checkpoints from `840341478` through `840763332`. -/
def gs2426 : List (ℕ × ℕ × ℕ) := [(25582, 20549349328, 20549349333), (24968, 0, 0), (24838, 0, 0),
  (24926, 0, 0), (25074, 0, 0), (24142, 0, 0), (23264, 0, 0), (23836, 0, 0), (24654, 0, 0), (24564,
  0, 0), (24594, 0, 0), (24756, 0, 0), (24654, 0, 0), (25062, 0, 0), (25194, 0, 0), (25820, 0, 0),
  (25926, 0, 0)]

theorem chunk2426 : resEqT (outerT3 2 1 1 10 840341478 840316103797511399 840318585753770190
  20549318872 20549318906 gs2426)
    840763332 840737821741659619 840740304304482135 20549820750 20549820785 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
