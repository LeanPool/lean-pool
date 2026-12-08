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

/-- Window widths and logarithmic thresholds from `4005392` to `4067005`. -/
def windows3Part8 : List (ℕ × ℕ) :=
  [(3142, 61), (3020, 61), (2988, 61), (2962, 61), (2880, 61), (2866, 61), (2844, 61), (2766,
  61), (2660, 61), (2710, 61), (2931, 61), (3164, 61), (3243, 61), (3270, 61), (3402, 61),
  (3432, 61), (3345, 61), (3315, 61), (3377, 61), (3296, 61)]

theorem witness3Part8 : walkM windows3Part8 4005392 178 = some (4067005, 200) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4067005` to `4133656`. -/
def windows3Part9 : List (ℕ × ℕ) :=
  [(3053, 61), (3087, 61), (3225, 61), (3432, 61), (3476, 61), (3364, 61), (3440, 61), (3534,
  61), (3698, 61), (3775, 61), (3632, 61), (3491, 61), (3481, 61), (3404, 61), (3308, 61),
  (3213, 61), (3074, 61), (3066, 61), (3006, 61), (2892, 61)]

theorem witness3Part9 : walkM windows3Part9 4067005 200 = some (4133656, 304) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
