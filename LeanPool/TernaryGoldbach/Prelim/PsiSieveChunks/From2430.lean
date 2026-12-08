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

/-- Prime counts and logarithm checkpoints from `842002390` through `842405116`. -/
def gs2430 : List (ℕ × ℕ × ℕ) := [(26012, 20551324301, 20551324306), (25588, 0, 0), (25388, 0, 0),
  (25504, 0, 0), (25226, 0, 0), (24628, 0, 0), (25086, 0, 0), (24996, 0, 0), (24330, 0, 0), (24570,
  0, 0), (25028, 0, 0), (25116, 0, 0), (25510, 0, 0), (24614, 0, 0), (25414, 0, 0), (25716, 0, 0)]

theorem chunk2430 : resEqT (outerT3 2 1 1 10 842002390 841976217939933004 841978702397635204
  20551293394 20551293429 gs2430)
    842405116 842379808619968130 842382293665068350 20551771576 20551771608 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
