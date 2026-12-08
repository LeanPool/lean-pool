/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 9 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `7350701` to `7414384`. -/
def windows9Part6 : List (ℕ × ℕ) :=
  [(3001, 65), (2920, 65), (3008, 65), (3059, 65), (3020, 65), (3036, 65), (3023, 65), (2940,
  65), (2909, 65), (2855, 65), (2886, 65), (3006, 65), (3029, 65), (3133, 65), (3378, 65),
  (3525, 65), (3587, 65), (3666, 65), (3810, 65), (3892, 65)]

theorem witness9Part6 : walkM windows9Part6 7350701 (-606) = some (7414384, -376) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7414384` to `7492341`. -/
def windows9Part7 : List (ℕ × ℕ) :=
  [(3869, 65), (3827, 65), (3804, 65), (3810, 65), (3727, 65), (3564, 65), (3537, 65), (3646,
  65), (3764, 65), (3696, 65), (3860, 65), (4085, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness9Part7 : walkM windows9Part7 7414384 (-376) = some (7492341, -118) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
