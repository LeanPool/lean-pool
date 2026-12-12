/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 46 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `36539348` to `36621268`. -/
def windows46Part2 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness46Part2 : walkM windows46Part2 36539348 1828 = some (36621268, 1962) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `36621268` to `36703188`. -/
def windows46Part3 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness46Part3 : walkM windows46Part3 36621268 1962 = some (36703188, 2176) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
