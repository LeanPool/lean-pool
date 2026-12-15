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

/-- Prime counts and logarithm checkpoints from `948170972` through `948580835`. -/
def gs2688 : List (ℕ × ℕ × ℕ) := [(23668, 20670070353, 20670070358), (23751, 0, 0), (23750, 0, 0),
  (23214, 0, 0), (23109, 0, 0), (22325, 0, 0), (22304, 0, 0), (22056, 0, 0), (23544, 0, 0), (23441,
  0, 0), (22448, 0, 0), (22924, 0, 0), (22180, 0, 0), (21850, 0, 0), (21870, 0, 0), (22076, 0, 0),
  (22304, 0, 0), (23049, 0, 0)]

theorem chunk2688 : resEqT (outerT3 2 1 1 10 948170972 948133055633405696 948135675418724761
  20670045377 20670045409 gs2688)
    948580835 948542429938045545 948545050199449653 20670477554 20670477583 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
