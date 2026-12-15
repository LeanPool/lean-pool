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

/-- Prime counts and logarithm checkpoints from `994127233` through `994550817`. -/
def gs2799 : List (ℕ × ℕ × ℕ) := [(28011, 20717403931, 20717403936), (27514, 0, 0), (27430, 0, 0),
  (27721, 0, 0), (27597, 0, 0), (27886, 0, 0), (28695, 0, 0), (28467, 0, 0), (29067, 0, 0), (28923,
  0, 0), (28550, 0, 0), (28508, 0, 0), (28219, 0, 0), (28487, 0, 0), (28509, 0, 0)]

theorem chunk2799 : resEqT (outerT3 2 1 1 10 994127233 994092184963191405 994094864426214166
  20717375741 20717375772 gs2799)
    994550817 994517081707645629 994519761753629542 20717801737 20717801768 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
