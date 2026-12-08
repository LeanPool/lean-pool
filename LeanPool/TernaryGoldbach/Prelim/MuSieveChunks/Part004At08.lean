/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 4 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4565880` to `4626586`. -/
def windows4Part8 : List (ℕ × ℕ) :=
  [(2901, 62), (2936, 62), (2813, 62), (2735, 62), (2748, 62), (2827, 62), (2936, 62), (2949,
  62), (3001, 62), (3204, 62), (3299, 62), (3232, 62), (3103, 62), (3045, 62), (3112, 62),
  (3237, 62), (3170, 62), (3097, 62), (3133, 62), (3228, 62)]

theorem witness4Part8 : walkM windows4Part8 4565880 366 = some (4626586, 216) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4626586` to `4696573`. -/
def windows4Part9 : List (ℕ × ℕ) :=
  [(3266, 62), (3262, 62), (3304, 62), (3359, 62), (3508, 62), (3524, 62), (3552, 62), (3527,
  62), (3480, 62), (3328, 62), (3218, 62), (3208, 62), (3206, 62), (3397, 62), (3528, 62),
  (3625, 62), (3772, 62), (4010, 62), (3970, 62), (3943, 62)]

theorem witness4Part9 : walkM windows4Part9 4626586 216 = some (4696573, -59) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
