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

/-- Prime counts and logarithm checkpoints from `212971391` through `213372343`. -/
def gs886 : List (ℕ × ℕ × ℕ) := [(11736, 19176723502, 19176723507), (11814, 0, 0), (11929, 0, 0),
  (12005, 0, 0), (12409, 0, 0), (12465, 0, 0), (12447, 0, 0), (12389, 0, 0), (12351, 0, 0), (12102,
  0, 0), (12006, 0, 0), (12427, 0, 0), (12294, 0, 0), (12351, 0, 0), (13022, 0, 0), (13042, 0, 0),
  (12504, 0, 0), (12467, 0, 0), (12006, 0, 0), (12063, 0, 0), (12198, 0, 0), (12025, 0, 0), (12102,
  0, 0), (11777, 0, 0), (11814, 0, 0), (12045, 0, 0), (11891, 0, 0), (12045, 0, 0), (11968, 0, 0),
  (11776, 0, 0), (11719, 0, 0), (11853, 0, 0), (11910, 0, 0)]

theorem chunk886 : resEqT (outerT3 2 1 1 10 212971391 212953940889445300 212955230130501560
  19176668332 19176668468 gs886)
    213372343 213355155025060847 213356445460708353 19178549216 19178549357 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
