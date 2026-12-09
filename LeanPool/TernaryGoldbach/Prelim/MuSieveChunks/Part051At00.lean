/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 51 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `40461636` to `40543556`. -/
def windows51Part0 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness51Part0 : walkM windows51Part0 40461636 (-972) = some (40543556, -1102) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `40543556` to `40625476`. -/
def windows51Part1 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness51Part1 : walkM windows51Part1 40543556 (-1102) = some (40625476, -905) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
