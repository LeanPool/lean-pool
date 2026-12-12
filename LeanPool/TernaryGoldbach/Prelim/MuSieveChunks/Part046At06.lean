/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 46 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `36867028` to `36943297`. -/
def windows46Part6 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (3990, 74), (3938,
  74), (3969, 74), (3817, 74), (3703, 74), (3609, 74), (3503, 74), (3568, 74), (3595, 74),
  (3597, 74), (3629, 74), (3575, 74), (3572, 74), (3628, 74)]

theorem witness46Part6 : walkM windows46Part6 36867028 2099 = some (36943297, 2369) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `36943297` to `37023193`. -/
def windows46Part7 : List (ℕ × ℕ) :=
  [(3676, 74), (3769, 74), (3804, 74), (3822, 74), (3873, 74), (3831, 74), (3892, 74), (4077,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness46Part7 : walkM windows46Part7 36943297 2369 = some (37023193, 2013) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
