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

/-- Prime counts and logarithm checkpoints from `993705150` through `994127233`. -/
def gs2798 : List (ℕ × ℕ × ℕ) := [(28901, 20716980172, 20716980177), (28777, 0, 0), (28487, 0, 0),
  (28776, 0, 0), (28632, 0, 0), (27845, 0, 0), (27264, 0, 0), (27679, 0, 0), (27783, 0, 0), (28901,
  0, 0), (28467, 0, 0), (27492, 0, 0), (27597, 0, 0), (27658, 0, 0), (27824, 0, 0)]

theorem chunk2798 : resEqT (outerT3 2 1 1 10 993705150 993671005311596592 993673684198564799
  20716951076 20716951106 gs2798)
    994127233 994092184963191405 994094864426214166 20717375741 20717375772 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
