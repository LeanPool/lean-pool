/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 32 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `25280733` to `25362653`. -/
def windows32Part2 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness32Part2 : walkM windows32Part2 25280733 759 = some (25362653, 917) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `25362653` to `25444573`. -/
def windows32Part3 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness32Part3 : walkM windows32Part3 25362653 917 = some (25444573, 1244) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
