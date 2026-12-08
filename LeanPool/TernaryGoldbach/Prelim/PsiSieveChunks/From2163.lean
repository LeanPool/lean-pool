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

/-- Prime counts and logarithm checkpoints from `732274128` through `732693445`. -/
def gs2163 : List (ℕ × ℕ × ℕ) := [(24780, 20411699330, 20411699335), (24107, 0, 0), (24557, 0, 0),
  (24699, 0, 0), (25250, 0, 0), (25679, 0, 0), (25005, 0, 0), (25230, 0, 0), (24883, 0, 0), (24414,
  0, 0), (25046, 0, 0), (24455, 0, 0), (24495, 0, 0), (24924, 0, 0), (24761, 0, 0), (23373, 0, 0),
  (23659, 0, 0)]

theorem chunk2163 : resEqT (outerT3 2 1 1 10 732274128 732244787706506588 732247121413548401
  20411665474 20411665514 gs2163)
    732693445 732662415875257128 732664750272009552 20412237932 20412237973 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
