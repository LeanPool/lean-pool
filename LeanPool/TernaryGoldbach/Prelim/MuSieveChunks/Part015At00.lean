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

/-- Window widths and logarithmic thresholds from `11365496` to `11447416`. -/
def windows15Part0 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness15Part0 : walkM windows15Part0 11365496 (-241) = some (11447416, 190) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `11447416` to `11529336`. -/
def windows15Part1 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness15Part1 : walkM windows15Part1 11447416 190 = some (11529336, -98) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
