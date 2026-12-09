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

/-- Prime counts and logarithm checkpoints from `780401632` through `780810523`. -/
def gs2281 : List (ℕ × ℕ × ℕ) := [(13166, 20475336126, 20475336131), (12941, 0, 0), (13310, 0, 0),
  (12961, 0, 0), (12572, 0, 0), (12552, 0, 0), (12798, 0, 0), (12552, 0, 0), (13043, 0, 0), (13084,
  0, 0), (13023, 0, 0), (12920, 0, 0), (12655, 0, 0), (12470, 0, 0), (12695, 0, 0), (13433, 0, 0),
  (13309, 0, 0), (12839, 0, 0), (12982, 0, 0), (13309, 0, 0), (13658, 0, 0), (13392, 0, 0), (13268,
  0, 0), (13904, 0, 0), (13842, 0, 0), (13433, 0, 0), (13371, 0, 0), (13739, 0, 0), (13494, 0, 0),
  (14088, 0, 0), (14088, 0, 0)]

theorem chunk2281 : resEqT (outerT3 2 1 1 10 780401632 780358927361395814 780361318717560173
  20475319236 20475319278 gs2281)
    780810523 780768705008380977 780771096703503513 20475843048 20475843092 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
