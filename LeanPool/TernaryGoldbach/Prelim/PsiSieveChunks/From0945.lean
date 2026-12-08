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

/-- Prime counts and logarithm checkpoints from `235322968` through `235730150`. -/
def gs945 : List (ℕ × ℕ × ℕ) := [(10834, 19276515496, 19276515501), (10834, 0, 0), (10796, 0, 0),
  (10776, 0, 0), (11162, 0, 0), (11316, 0, 0), (10911, 0, 0), (10411, 0, 0), (10506, 0, 0), (10295,
  0, 0), (10178, 0, 0), (10391, 0, 0), (10353, 0, 0), (10545, 0, 0), (10815, 0, 0), (10970, 0, 0),
  (10661, 0, 0), (10256, 0, 0), (10352, 0, 0), (10970, 0, 0), (10892, 0, 0), (10989, 0, 0), (11413,
  0, 0), (11143, 0, 0), (11259, 0, 0), (11336, 0, 0), (11336, 0, 0), (11779, 0, 0), (11240, 0, 0),
  (10989, 0, 0), (11066, 0, 0), (10758, 0, 0), (10276, 0, 0), (9871, 0, 0), (9909, 0, 0), (9948, 0,
  0), (9833, 0, 0), (9813, 0, 0)]

theorem chunk945 : resEqT (outerT3 2 1 1 10 235322968 235303122179989978 235304466544147336
  19276469411 19276469512 gs945)
    235730150 235709044478544867 235710389803864733 19278198216 19278198336 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
