/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 8 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `6534092` to `6570042`. -/
def windows8Part2 : List (ℕ × ℕ) :=
  [(1796, 64), (1840, 64), (1777, 64), (1735, 64), (1776, 64), (1749, 64), (1668, 64), (1693,
  64), (1787, 64), (1749, 64), (1670, 64), (1630, 64), (1568, 64), (1552, 64), (1728, 64),
  (1979, 64), (2111, 64), (2137, 64), (2053, 64), (1952, 64)]

theorem witness8Part2 : walkM windows8Part2 6534092 921 = some (6570042, 871) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6570042` to `6614537`. -/
def windows8Part3 : List (ℕ × ℕ) :=
  [(1943, 64), (1971, 64), (2062, 64), (2064, 64), (1944, 64), (1896, 64), (1994, 64), (2038,
  64), (2051, 64), (2103, 64), (2080, 64), (2096, 64), (2132, 64), (2214, 64), (2442, 64),
  (2649, 64), (2779, 64), (2777, 64), (2675, 64), (2585, 64)]

theorem witness8Part3 : walkM windows8Part3 6570042 871 = some (6614537, 708) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
