/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 41 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `32313753` to `32395673`. -/
def windows41Part0 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness41Part0 : walkM windows41Part0 32313753 (-1385) = some (32395673, -1540) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `32395673` to `32477593`. -/
def windows41Part1 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness41Part1 : walkM windows41Part1 32395673 (-1540) = some (32477593, -1593) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
