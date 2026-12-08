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

/-- Prime counts and logarithm checkpoints from `201622739` through `202024748`. -/
def gs858 : List (ℕ × ℕ × ℕ) := [(10804, 19121962462, 19121962467), (11073, 0, 0), (10422, 0, 0),
  (10384, 0, 0), (10441, 0, 0), (10021, 0, 0), (9963, 0, 0), (10231, 0, 0), (9964, 0, 0), (10231, 0,
  0), (10824, 0, 0), (10977, 0, 0), (10518, 0, 0), (10270, 0, 0), (10346, 0, 0), (10690, 0, 0),
  (10958, 0, 0), (10461, 0, 0), (10442, 0, 0), (10671, 0, 0), (10576, 0, 0), (10709, 0, 0), (11035,
  0, 0), (10404, 0, 0), (10729, 0, 0), (10786, 0, 0), (10423, 0, 0), (11264, 0, 0), (11035, 0, 0),
  (11494, 0, 0), (11475, 0, 0), (11762, 0, 0), (11972, 0, 0), (12278, 0, 0), (12355, 0, 0), (12106,
  0, 0), (11915, 0, 0)]

theorem chunk858 : resEqT (outerT3 2 1 1 10 201622739 201605144981346993 201606401274545727
  19121908807 19121908953 gs858)
    202024748 202008389165648407 202009646599186907 19123900690 19123900834 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
