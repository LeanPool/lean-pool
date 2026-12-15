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

/-- Prime counts and logarithm checkpoints from `842405116` through `842817658`. -/
def gs2431 : List (ℕ × ℕ × ℕ) := [(26036, 20551802496, 20551802501), (25918, 0, 0), (26570, 0, 0),
  (26068, 0, 0), (26904, 0, 0), (27078, 0, 0), (26216, 0, 0), (26172, 0, 0), (25918, 0, 0), (26426,
  0, 0), (25204, 0, 0), (25002, 0, 0), (25044, 0, 0), (25040, 0, 0), (24558, 0, 0), (24388, 0, 0)]

theorem chunk2431 : resEqT (outerT3 2 1 1 10 842405116 842379808619968130 842382293665068350
  20551771576 20551771608 gs2431)
    842817658 842793684836982628 842796170499086215 20552261174 20552261208 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
