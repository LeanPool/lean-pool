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

/-- Prime counts and logarithm checkpoints from `998267902` through `998676592`. -/
def gs2809 : List (ℕ × ℕ × ℕ) := [(31166, 20721563454, 20721563459), (30630, 0, 0), (30432, 0, 0),
  (29322, 0, 0), (29238, 0, 0), (29212, 0, 0), (28904, 0, 0), (29134, 0, 0), (28586, 0, 0), (28450,
  0, 0), (28814, 0, 0), (28558, 0, 0), (28670, 0, 0), (27574, 0, 0)]

theorem chunk2809 : resEqT (outerT3 2 1 1 10 998267902 998237316279199386 998240001735280081
  20721532223 20721532251 gs2809)
    998676592 998649492057598517 998652178096086139 20721941537 20721941567 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
