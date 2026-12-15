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

/-- Prime counts and logarithm checkpoints from `989162766` through `989582892`. -/
def gs2787 : List (ℕ × ℕ × ℕ) := [(27714, 20712397467, 20712397472), (28129, 0, 0), (28252, 0, 0),
  (28812, 0, 0), (28998, 0, 0), (29227, 0, 0), (28501, 0, 0), (28191, 0, 0), (27631, 0, 0), (27570,
  0, 0), (27238, 0, 0), (27838, 0, 0), (27155, 0, 0), (27135, 0, 0), (27735, 0, 0)]

theorem chunk2787 : resEqT (outerT3 2 1 1 10 989162766 989127578952468128 989130251467577092
  20712369438 20712369466 gs2787)
    989582892 989547484827509034 989550157917106467 20712794077 20712794107 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
