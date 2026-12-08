/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 18 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `14144200` to `14223902`. -/
def windows18Part6 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4002, 69),
  (3814, 69), (3734, 69), (3610, 69), (3572, 69), (3626, 69)]

theorem witness18Part6 : walkM windows18Part6 14144200 504 = some (14223902, 1042) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `14223902` to `14303453`. -/
def windows18Part7 : List (ℕ × ℕ) :=
  [(3635, 69), (3495, 69), (3486, 69), (3747, 69), (3977, 69), (4059, 69), (3993, 69), (4007,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness18Part7 : walkM windows18Part7 14223902 1042 = some (14303453, 627) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
