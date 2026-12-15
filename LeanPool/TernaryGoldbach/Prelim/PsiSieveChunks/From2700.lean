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

/-- Prime counts and logarithm checkpoints from `953064126` through `953467060`. -/
def gs2700 : List (ℕ × ℕ × ℕ) := [(19104, 20675212790, 20675212795), (19477, 0, 0), (19683, 0, 0),
  (19684, 0, 0), (19828, 0, 0), (19766, 0, 0), (20015, 0, 0), (19394, 0, 0), (20221, 0, 0), (20159,
  0, 0), (20407, 0, 0), (20904, 0, 0), (20283, 0, 0), (20779, 0, 0), (20284, 0, 0), (20448, 0, 0),
  (20325, 0, 0), (20594, 0, 0), (20634, 0, 0), (20945, 0, 0)]

theorem chunk2700 : resEqT (outerT3 2 1 1 10 953064126 953021487321887615 953024112236627383
  20675192731 20675192764 gs2700)
    953467060 953426125443712991 953428750772622304 20675615420 20675615452 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
