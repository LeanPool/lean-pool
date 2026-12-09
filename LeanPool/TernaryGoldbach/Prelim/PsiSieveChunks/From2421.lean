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

/-- Prime counts and logarithm checkpoints from `838287388` through `838693810`. -/
def gs2421 : List (ℕ × ℕ × ℕ) := [(23918, 20546900074, 20546900079), (24316, 0, 0), (24656, 0, 0),
  (24538, 0, 0), (25320, 0, 0), (24426, 0, 0), (24186, 0, 0), (23172, 0, 0), (22626, 0, 0), (22580,
  0, 0), (23644, 0, 0), (23538, 0, 0), (23232, 0, 0), (24246, 0, 0), (24306, 0, 0), (23924, 0, 0),
  (23794, 0, 0)]

theorem chunk2421 : resEqT (outerT3 2 1 1 10 838287388 838264069636870268 838266548527974659
  20546871527 20546871561 gs2421)
    838693810 838670429630496593 838672909086174476 20547356236 20547356268 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
