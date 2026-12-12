/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 70 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `56190276` to `56272196`. -/
def windows70Part2 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness70Part2 : walkM windows70Part2 56190276 137 = some (56272196, 289) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `56272196` to `56354116`. -/
def windows70Part3 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness70Part3 : walkM windows70Part3 56272196 289 = some (56354116, 351) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
