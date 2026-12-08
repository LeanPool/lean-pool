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

/-- Prime counts and logarithm checkpoints from `204451266` through `204863386`. -/
def gs865 : List (ℕ × ℕ × ℕ) := [(10449, 19135891301, 19135891306), (10678, 0, 0), (10908, 0, 0),
  (10679, 0, 0), (10813, 0, 0), (11004, 0, 0), (11138, 0, 0), (11310, 0, 0), (11291, 0, 0), (11253,
  0, 0), (11770, 0, 0), (12056, 0, 0), (11273, 0, 0), (10832, 0, 0), (10946, 0, 0), (10641, 0, 0),
  (10832, 0, 0), (11043, 0, 0), (10660, 0, 0), (10717, 0, 0), (10641, 0, 0), (10909, 0, 0), (10851,
  0, 0), (10813, 0, 0), (10948, 0, 0), (10947, 0, 0), (10909, 0, 0), (11425, 0, 0), (11197, 0, 0),
  (10756, 0, 0), (10985, 0, 0), (11081, 0, 0), (11465, 0, 0), (12191, 0, 0), (12230, 0, 0), (12306,
  0, 0), (12173, 0, 0)]

theorem chunk865 : resEqT (outerT3 2 1 1 10 204451266 204433117951025826 204434381976377387
  19135840128 19135840269 gs865)
    204863386 204846702908345071 204847968113450219 19137853832 19137853981 = true := by
  decide +kernel

end TernaryGoldbach.Prelim.SieveTab
