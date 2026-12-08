/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 66 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `52913476` to `52995396`. -/
def windows66Part2 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness66Part2 : walkM windows66Part2 52913476 (-599) = some (52995396, -388) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `52995396` to `53077316`. -/
def windows66Part3 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness66Part3 : walkM windows66Part3 52995396 (-388) = some (53077316, -493) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
