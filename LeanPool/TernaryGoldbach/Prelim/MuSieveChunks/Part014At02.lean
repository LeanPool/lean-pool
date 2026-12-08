/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 14 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `10710136` to `10792056`. -/
def windows14Part2 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness14Part2 : walkM windows14Part2 10710136 357 = some (10792056, 519) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10792056` to `10873976`. -/
def windows14Part3 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness14Part3 : walkM windows14Part3 10792056 519 = some (10873976, 477) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
