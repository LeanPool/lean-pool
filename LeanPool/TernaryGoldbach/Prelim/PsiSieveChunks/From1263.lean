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

/-- Prime counts and logarithm checkpoints from `364944096` through `365350439`. -/
def gs1263 : List (ℕ × ℕ × ℕ) := [(10331, 19715283044, 19715283049), (10726, 0, 0), (10962, 0, 0),
  (11002, 0, 0), (11100, 0, 0), (11061, 0, 0), (10765, 0, 0), (10765, 0, 0), (10963, 0, 0), (11061,
  0, 0), (11021, 0, 0), (10726, 0, 0), (11317, 0, 0), (11318, 0, 0), (11297, 0, 0), (11357, 0, 0),
  (11751, 0, 0), (11771, 0, 0), (11574, 0, 0), (11633, 0, 0), (12146, 0, 0), (11988, 0, 0), (12066,
  0, 0), (11870, 0, 0), (11850, 0, 0), (11455, 0, 0), (11042, 0, 0), (10982, 0, 0), (10746, 0, 0),
  (11298, 0, 0), (11180, 0, 0), (11574, 0, 0), (10864, 0, 0), (11475, 0, 0), (11535, 0, 0), (11771,
  0, 0)]

theorem chunk1263 : resEqT (outerT3 2 1 1 10 364944096 364916220710346824 364917895477308271
  19715254702 19715254773 gs1263)
    365350439 365323903917538821 365325579325178658 19716367523 19716367597 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
