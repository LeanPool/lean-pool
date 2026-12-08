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

/-- Prime counts and logarithm checkpoints from `923432021` through `923858061`. -/
def gs2628 : List (ℕ × ℕ × ℕ) := [(29233, 20643639399, 20643639404), (29831, 0, 0), (29232, 0, 0),
  (28304, 0, 0), (27415, 0, 0), (27746, 0, 0), (28696, 0, 0), (28758, 0, 0), (28448, 0, 0), (28861,
  0, 0), (28242, 0, 0), (27705, 0, 0), (28200, 0, 0), (27933, 0, 0), (27436, 0, 0)]

theorem chunk2628 : resEqT (outerT3 2 1 1 10 923432021 923400478184178798 923403068283879181
  20643607729 20643607760 gs2628)
    923858061 923824522950027671 923827113681983895 20644068990 20644069019 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
