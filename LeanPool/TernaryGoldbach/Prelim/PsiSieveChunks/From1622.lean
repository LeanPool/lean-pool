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

/-- Prime counts and logarithm checkpoints from `511301549` through `511682610`. -/
def gs1622 : List (ℕ × ℕ × ℕ) := [(9887, 20052489424, 20052489429), (9826, 0, 0), (9565, 0, 0),
  (9726, 0, 0), (9365, 0, 0), (9445, 0, 0), (9486, 0, 0), (9284, 0, 0), (9365, 0, 0), (9947, 0, 0),
  (10067, 0, 0), (10548, 0, 0), (10107, 0, 0), (10147, 0, 0), (9886, 0, 0), (10268, 0, 0), (10528,
  0, 0), (10468, 0, 0), (10167, 0, 0), (10127, 0, 0), (10007, 0, 0), (10087, 0, 0), (9546, 0, 0),
  (9365, 0, 0), (9004, 0, 0), (9105, 0, 0), (8242, 0, 0), (8442, 0, 0), (8122, 0, 0), (8202, 0, 0),
  (8603, 0, 0), (8583, 0, 0), (9366, 0, 0), (9505, 0, 0), (9526, 0, 0), (8924, 0, 0), (8924, 0, 0),
  (9325, 0, 0), (10087, 0, 0), (9887, 0, 0)]

theorem chunk1622 : resEqT (outerT3 2 1 1 10 511301549 511266212164279953 511268189862846622
  20052470060 20052470122 gs1622)
    511682610 511647677231041747 511649655285919989 20053215059 20053215120 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
