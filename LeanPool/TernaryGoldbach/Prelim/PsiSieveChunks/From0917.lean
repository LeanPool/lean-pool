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

/-- Prime counts and logarithm checkpoints from `224696742` through `225097525`. -/
def gs917 : List (ℕ × ℕ × ℕ) := [(13020, 19230320178, 19230320183), (13288, 0, 0), (13193, 0, 0),
  (12905, 0, 0), (12827, 0, 0), (12597, 0, 0), (12289, 0, 0), (12232, 0, 0), (11885, 0, 0), (11828,
  0, 0), (11616, 0, 0), (11289, 0, 0), (11020, 0, 0), (11020, 0, 0), (11578, 0, 0), (11732, 0, 0),
  (12424, 0, 0), (12174, 0, 0), (12155, 0, 0), (12213, 0, 0), (12501, 0, 0), (12232, 0, 0), (12924,
  0, 0), (13271, 0, 0), (12905, 0, 0), (13232, 0, 0), (13136, 0, 0), (13656, 0, 0), (13386, 0, 0),
  (13328, 0, 0), (13502, 0, 0), (13425, 0, 0)]

theorem chunk917 : resEqT (outerT3 2 1 1 10 224696742 224679782238536779 224681101139588644
  19230262169 19230262305 gs917)
    225097525 225080674329944055 225081994397047399 19232044242 19232044375 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
