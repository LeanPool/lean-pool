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

/-- Prime counts and logarithm checkpoints from `531553979` through `531960009`. -/
def gs1674 : List (ℕ × ℕ × ℕ) := [(12738, 20091339271, 20091339276), (13241, 0, 0), (13381, 0, 0),
  (13542, 0, 0), (13583, 0, 0), (13401, 0, 0), (13281, 0, 0), (13181, 0, 0), (13120, 0, 0), (12900,
  0, 0), (13080, 0, 0), (12939, 0, 0), (12920, 0, 0), (12899, 0, 0), (12859, 0, 0), (12739, 0, 0),
  (12598, 0, 0), (12136, 0, 0), (12277, 0, 0), (11613, 0, 0), (11614, 0, 0), (11633, 0, 0), (12056,
  0, 0), (12015, 0, 0), (12136, 0, 0), (12076, 0, 0), (12458, 0, 0), (12658, 0, 0), (12839, 0, 0),
  (12619, 0, 0), (12759, 0, 0), (12739, 0, 0)]

theorem chunk1674 : resEqT (outerT3 2 1 1 10 531553979 531520606726563860 531522607021420320
  20091315286 20091315337 gs1674)
    531960009 531926478857199001 531928479635453351 20092078849 20092078899 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
