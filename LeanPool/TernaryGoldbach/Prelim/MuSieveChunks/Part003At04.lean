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

/-- Window widths and logarithmic thresholds from `3742337` to `3806734`. -/
def windows3Part4 : List (ℕ × ℕ) :=
  [(3268, 61), (3268, 61), (3149, 61), (3196, 61), (3320, 61), (3491, 61), (3511, 61), (3418,
  61), (3327, 61), (3191, 61), (3226, 61), (3134, 61), (3052, 61), (3101, 61), (3124, 61),
  (3157, 61), (3142, 61), (3126, 61), (3128, 61), (3068, 61)]

theorem witness3Part4 : walkM windows3Part4 3742337 (-129) = some (3806734, 176) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3806734` to `3871885`. -/
def windows3Part5 : List (ℕ × ℕ) :=
  [(3062, 61), (3112, 61), (3288, 61), (3396, 61), (3441, 61), (3473, 61), (3476, 61), (3400,
  61), (3310, 61), (3322, 61), (3394, 61), (3410, 61), (3447, 61), (3412, 61), (3113, 61),
  (2955, 61), (2987, 61), (2998, 61), (3055, 61), (3100, 61)]

theorem witness3Part5 : walkM windows3Part5 3806734 176 = some (3871885, 185) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
