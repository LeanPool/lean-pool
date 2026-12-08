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

/-- Prime counts and logarithm checkpoints from `235730150` through `236105709`. -/
def gs946 : List (ℕ × ℕ × ℕ) := [(9601, 19278239002, 19278239007), (9312, 0, 0), (9177, 0, 0),
  (9486, 0, 0), (9447, 0, 0), (9871, 0, 0), (9659, 0, 0), (9235, 0, 0), (9273, 0, 0), (8773, 0, 0),
  (8753, 0, 0), (8791, 0, 0), (9178, 0, 0), (9100, 0, 0), (9081, 0, 0), (9235, 0, 0), (9273, 0, 0),
  (9274, 0, 0), (9139, 0, 0), (8695, 0, 0), (9043, 0, 0), (9485, 0, 0), (8985, 0, 0), (9505, 0, 0),
  (9525, 0, 0), (9582, 0, 0), (9255, 0, 0), (9389, 0, 0), (9448, 0, 0), (9216, 0, 0), (9640, 0, 0),
  (9737, 0, 0), (9737, 0, 0), (9794, 0, 0), (9660, 0, 0), (9775, 0, 0), (10238, 0, 0), (10103, 0,
  0), (9583, 0, 0), (9506, 0, 0)]

theorem chunk946 : resEqT (outerT3 2 1 1 10 235730150 235709044478544867 235710389803864733
  19278198216 19278198336 gs946)
    236105709 236084579639216807 236085925741498501 19279790131 19279790235 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
