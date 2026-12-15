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

/-- Prime counts and logarithm checkpoints from `523867432` through `524278168`. -/
def gs1655 : List (ℕ × ℕ × ℕ) := [(11183, 20076770562, 20076770567), (11384, 0, 0), (11103, 0, 0),
  (11485, 0, 0), (11083, 0, 0), (11906, 0, 0), (11886, 0, 0), (11645, 0, 0), (11926, 0, 0), (12107,
  0, 0), (11966, 0, 0), (12228, 0, 0), (12428, 0, 0), (12248, 0, 0), (12488, 0, 0), (12529, 0, 0),
  (12689, 0, 0), (12749, 0, 0), (12449, 0, 0), (12589, 0, 0), (12609, 0, 0), (12850, 0, 0), (13111,
  0, 0), (12850, 0, 0), (12990, 0, 0), (12931, 0, 0), (12488, 0, 0), (12047, 0, 0), (11425, 0, 0),
  (11324, 0, 0), (11525, 0, 0), (11384, 0, 0), (11686, 0, 0), (11445, 0, 0)]

theorem chunk1655 : resEqT (outerT3 2 1 1 10 523867432 523832839681210788 523834830683184468
  20076749192 20076749245 gs1655)
    524278168 524244320430127835 524246311906168404 20077532930 20077532986 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
