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

/-- Prime counts and logarithm checkpoints from `364535390` through `364944096`. -/
def gs1262 : List (ℕ × ℕ × ℕ) := [(11257, 19714165074, 19714165079), (10922, 0, 0), (11415, 0, 0),
  (11337, 0, 0), (11336, 0, 0), (11139, 0, 0), (11238, 0, 0), (11277, 0, 0), (11731, 0, 0), (11829,
  0, 0), (11652, 0, 0), (11238, 0, 0), (10902, 0, 0), (10824, 0, 0), (11317, 0, 0), (10942, 0, 0),
  (10508, 0, 0), (11159, 0, 0), (11120, 0, 0), (10824, 0, 0), (10923, 0, 0), (10902, 0, 0), (10923,
  0, 0), (10509, 0, 0), (10035, 0, 0), (10272, 0, 0), (10075, 0, 0), (9917, 0, 0), (9858, 0, 0),
  (9818, 0, 0), (9819, 0, 0), (10154, 0, 0), (10311, 0, 0), (10450, 0, 0), (10095, 0, 0), (10331, 0,
  0), (10232, 0, 0), (10115, 0, 0)]

theorem chunk1262 : resEqT (outerT3 2 1 1 10 364535390 364508461987484991 364510136142226880
  19714134158 19714134235 gs1262)
    364944096 364916220710346824 364917895477308271 19715254702 19715254773 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
