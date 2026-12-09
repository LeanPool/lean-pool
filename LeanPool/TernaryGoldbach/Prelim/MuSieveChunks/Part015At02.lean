/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 15 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `11529336` to `11611256`. -/
def windows15Part2 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness15Part2 : walkM windows15Part2 11529336 (-98) = some (11611256, -557) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `11611256` to `11693176`. -/
def windows15Part3 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness15Part3 : walkM windows15Part3 11611256 (-557) = some (11693176, -636) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
