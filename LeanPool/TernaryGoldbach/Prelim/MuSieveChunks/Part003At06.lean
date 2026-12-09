/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 3 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `3871885` to `3935785`. -/
def windows3Part6 : List (ℕ × ℕ) :=
  [(3095, 61), (3089, 61), (3056, 61), (3179, 61), (3324, 61), (3381, 61), (3345, 61), (3216,
  61), (3214, 61), (3256, 61), (3205, 61), (3120, 61), (3073, 61), (3092, 61), (3110, 61),
  (3062, 61), (3100, 61), (3186, 61), (3340, 61), (3457, 61)]

theorem witness3Part6 : walkM windows3Part6 3871885 185 = some (3935785, 79) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3935785` to `4005392`. -/
def windows3Part7 : List (ℕ × ℕ) :=
  [(3508, 61), (3605, 61), (3702, 61), (3677, 61), (3624, 61), (3665, 61), (3646, 61), (3658,
  61), (3682, 61), (3468, 61), (3410, 61), (3423, 61), (3437, 61), (3474, 61), (3398, 61),
  (3384, 61), (3315, 61), (3212, 61), (3156, 61), (3163, 61)]

theorem witness3Part7 : walkM windows3Part7 3935785 79 = some (4005392, 178) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
