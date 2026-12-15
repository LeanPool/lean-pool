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

/-- Prime counts and logarithm checkpoints from `213372343` through `213774448`. -/
def gs887 : List (ℕ × ℕ × ℕ) := [(12026, 19178605644, 19178605649), (12026, 0, 0), (12141, 0, 0),
  (12045, 0, 0), (11565, 0, 0), (11739, 0, 0), (12064, 0, 0), (12218, 0, 0), (12275, 0, 0), (12506,
  0, 0), (12198, 0, 0), (12237, 0, 0), (12276, 0, 0), (11969, 0, 0), (11546, 0, 0), (11355, 0, 0),
  (11432, 0, 0), (11547, 0, 0), (11796, 0, 0), (11393, 0, 0), (11298, 0, 0), (11202, 0, 0), (10990,
  0, 0), (10972, 0, 0), (10204, 0, 0), (9955, 0, 0), (10051, 0, 0), (10071, 0, 0), (10396, 0, 0),
  (10588, 0, 0), (10473, 0, 0), (10032, 0, 0), (9457, 0, 0), (9533, 0, 0), (9245, 0, 0), (9284, 0,
  0)]

theorem chunk887 : resEqT (outerT3 2 1 1 10 213372343 213355155025060847 213356445460708353
  19178549216 19178549357 gs887)
    213774448 213754720766117613 213756012301100222 19180431966 19180432105 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
