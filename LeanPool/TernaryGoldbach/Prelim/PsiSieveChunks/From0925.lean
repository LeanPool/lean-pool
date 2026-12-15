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

/-- Prime counts and logarithm checkpoints from `227922480` through `228266029`. -/
def gs925 : List (ℕ × ℕ × ℕ) := [(9160, 19244556315, 19244556320), (8565, 0, 0), (8372, 0, 0),
  (8468, 0, 0), (8757, 0, 0), (9103, 0, 0), (8622, 0, 0), (8719, 0, 0), (8430, 0, 0), (7987, 0, 0),
  (7814, 0, 0), (7256, 0, 0), (7563, 0, 0), (7160, 0, 0), (7217, 0, 0), (7198, 0, 0), (7276, 0, 0),
  (7390, 0, 0), (7622, 0, 0), (7448, 0, 0), (7545, 0, 0), (8083, 0, 0), (8141, 0, 0), (8373, 0, 0),
  (8430, 0, 0), (8718, 0, 0), (8989, 0, 0), (9296, 0, 0), (9200, 0, 0), (9411, 0, 0), (9739, 0, 0),
  (10047, 0, 0), (9681, 0, 0), (9508, 0, 0), (9951, 0, 0), (9508, 0, 0), (9354, 0, 0), (9951, 0, 0),
  (9816, 0, 0), (9681, 0, 0)]

theorem chunk925 : resEqT (outerT3 2 1 1 10 227922480 227901446780846401 227902774148573354
  19244516067 19244516191 gs925)
    228266029 228245628900501110 228246956949641475 19246022251 19246022349 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
