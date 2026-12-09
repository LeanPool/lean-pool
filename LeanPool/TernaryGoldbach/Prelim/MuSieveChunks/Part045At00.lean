/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 45 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `35565272` to `35647141`. -/
def windows45Part0 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4054, 74), (4087, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness45Part0 : walkM windows45Part0 35565272 2066 = some (35647141, 2056) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `35647141` to `35729061`. -/
def windows45Part1 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness45Part1 : walkM windows45Part1 35647141 2056 = some (35729061, 1951) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
