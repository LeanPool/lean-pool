/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 9 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `7029704` to `7087509`. -/
def windows9Part0 : List (ℕ × ℕ) :=
  [(3812, 64), (3634, 64), (3462, 64), (3432, 64), (3285, 64), (3100, 64), (2976, 64), (2840,
  64), (2812, 65), (2769, 65), (2863, 65), (2984, 65), (2911, 65), (2757, 65), (2673, 65),
  (2488, 65), (2306, 65), (2224, 65), (2206, 65), (2271, 65)]

theorem witness9Part0 : walkM windows9Part0 7029704 (-326) = some (7087509, -826) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7087509` to `7124594`. -/
def windows9Part1 : List (ℕ × ℕ) :=
  [(2257, 65), (2175, 65), (2187, 65), (2204, 65), (2034, 65), (1903, 65), (1877, 65), (1734,
  65), (1598, 65), (1588, 65), (1563, 65), (1580, 65), (1596, 65), (1696, 65), (1677, 65),
  (1628, 65), (1795, 65), (1971, 65), (2034, 65), (1988, 65)]

theorem witness9Part1 : walkM windows9Part1 7087509 (-826) = some (7124594, -935) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
