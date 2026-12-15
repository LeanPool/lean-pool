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

/-- Window widths and logarithmic thresholds from `3487438` to `3550900`. -/
def windows3Part0 : List (ℕ × ℕ) :=
  [(2703, 60), (2796, 60), (2859, 60), (3062, 60), (3252, 60), (3244, 60), (3328, 60), (3430,
  60), (3340, 60), (3201, 60), (3101, 60), (3075, 60), (3280, 60), (3452, 61), (3497, 61),
  (3440, 61), (3342, 61), (3198, 61), (3015, 61), (2847, 61)]

theorem witness3Part0 : walkM windows3Part0 3487438 (-260) = some (3550900, 230) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3550900` to `3609317`. -/
def windows3Part1 : List (ℕ × ℕ) :=
  [(2750, 61), (2863, 61), (2981, 61), (2915, 61), (2757, 61), (2675, 61), (2784, 61), (2936,
  61), (2981, 61), (2906, 61), (2917, 61), (2839, 61), (2938, 61), (3108, 61), (2995, 61),
  (2972, 61), (2941, 61), (2967, 61), (3080, 61), (3112, 61)]

theorem witness3Part1 : walkM windows3Part1 3550900 230 = some (3609317, 131) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
