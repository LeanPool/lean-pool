/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 44 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `35099033` to `35180194`. -/
def windows44Part4 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4041, 74), (4096, 74), (4096, 74), (4062, 74),
  (4096, 74), (4096, 74), (3928, 74), (3868, 74), (3822, 74)]

theorem witness44Part4 : walkM windows44Part4 35099033 1970 = some (35180194, 2258) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `35180194` to `35252904`. -/
def windows44Part5 : List (ℕ × ℕ) :=
  [(3718, 74), (3690, 74), (3650, 74), (3629, 74), (3673, 74), (3646, 74), (3464, 74), (3412,
  74), (3510, 74), (3650, 74), (3768, 74), (3746, 74), (3804, 74), (3874, 74), (3840, 74),
  (3805, 74), (3695, 74), (3570, 74), (3347, 74), (3219, 74)]

theorem witness44Part5 : walkM windows44Part5 35180194 2258 = some (35252904, 2395) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
