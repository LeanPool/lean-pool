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

/-- Prime counts and logarithm checkpoints from `220090948` through `220412261`. -/
def gs904 : List (ℕ × ℕ × ℕ) := [(7953, 19209587551, 19209587556), (8030, 0, 0), (8146, 0, 0),
  (8088, 0, 0), (8356, 0, 0), (8415, 0, 0), (8606, 0, 0), (8876, 0, 0), (8626, 0, 0), (8376, 0, 0),
  (8568, 0, 0), (8626, 0, 0), (8683, 0, 0), (8933, 0, 0), (8665, 0, 0), (8837, 0, 0), (8319, 0, 0),
  (8068, 0, 0), (7743, 0, 0), (7800, 0, 0), (7896, 0, 0), (7857, 0, 0), (8050, 0, 0), (7973, 0, 0),
  (7665, 0, 0), (7493, 0, 0), (7089, 0, 0), (7339, 0, 0), (7569, 0, 0), (7512, 0, 0), (7435, 0, 0),
  (7589, 0, 0), (7300, 0, 0), (7704, 0, 0), (7993, 0, 0), (8299, 0, 0), (7858, 0, 0), (7723, 0, 0),
  (7685, 0, 0), (7570, 0, 0)]

theorem chunk904 : resEqT (outerT3 2 1 1 10 220090948 220069230891877135 220070538979882790
  19209551363 19209551473 gs904)
    220412261 220390426472501394 220391735173057770 19211010215 19211010313 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
