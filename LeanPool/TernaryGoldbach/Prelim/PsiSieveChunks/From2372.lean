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

/-- Prime counts and logarithm checkpoints from `817904046` through `818315608`. -/
def gs2372 : List (ℕ × ℕ × ℕ) := [(23904, 20522284808, 20522284813), (23616, 0, 0), (24184, 0, 0),
  (24270, 0, 0), (24248, 0, 0), (23992, 0, 0), (23562, 0, 0), (23328, 0, 0), (22746, 0, 0), (23054,
  0, 0), (23476, 0, 0), (23984, 0, 0), (23938, 0, 0), (24900, 0, 0), (25998, 0, 0), (25920, 0, 0),
  (26442, 0, 0)]

theorem chunk2372 : resEqT (outerT3 2 1 1 10 817904046 817881056042589711 817883502214743218
  20522255566 20522255604 gs2372)
    818315608 818289576755982789 818292023518367388 20522758632 20522758667 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
