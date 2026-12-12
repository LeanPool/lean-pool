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

/-- Prime counts and logarithm checkpoints from `828324150` through `828748759`. -/
def gs2397 : List (ℕ × ℕ × ℕ) := [(28788, 20534949873, 20534949878), (29174, 0, 0), (28630, 0, 0),
  (28906, 0, 0), (28358, 0, 0), (28560, 0, 0), (28252, 0, 0), (27792, 0, 0), (27608, 0, 0), (27504,
  0, 0), (27024, 0, 0), (27574, 0, 0), (28460, 0, 0), (28702, 0, 0), (29277, 0, 0)]

theorem chunk2397 : resEqT (outerT3 2 1 1 10 828324150 828295657754001165 828298120452732899
  20534915104 20534915140 gs2397)
    828748759 828719872951716646 828722336356891518 20535427587 20535427620 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
