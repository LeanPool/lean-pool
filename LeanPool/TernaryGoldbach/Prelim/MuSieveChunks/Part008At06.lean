/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 8 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `6734290` to `6803709`. -/
def windows8Part6 : List (ℕ × ℕ) :=
  [(3447, 64), (3401, 64), (3306, 64), (3248, 64), (3349, 64), (3493, 64), (3539, 64), (3696,
  64), (3813, 64), (3798, 64), (3720, 64), (3676, 64), (3566, 64), (3498, 64), (3550, 64),
  (3507, 64), (3288, 64), (3141, 64), (3170, 64), (3213, 64)]

theorem witness8Part6 : walkM windows8Part6 6734290 430 = some (6803709, 525) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6803709` to `6869014`. -/
def windows8Part7 : List (ℕ × ℕ) :=
  [(3153, 64), (2972, 64), (2950, 64), (3146, 64), (3143, 64), (3105, 64), (3036, 64), (3024,
  64), (3064, 64), (3080, 64), (3100, 64), (3122, 64), (3250, 64), (3379, 64), (3333, 64),
  (3368, 64), (3499, 64), (3747, 64), (3928, 64), (3906, 64)]

theorem witness8Part7 : walkM windows8Part7 6803709 525 = some (6869014, 318) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
