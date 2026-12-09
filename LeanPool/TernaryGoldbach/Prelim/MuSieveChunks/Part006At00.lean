/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 6 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5244876` to `5286822`. -/
def windows6Part0 : List (ℕ × ℕ) :=
  [(2252, 63), (2209, 63), (2115, 63), (1958, 63), (1899, 63), (1919, 63), (2076, 63), (2238,
  63), (2252, 63), (2252, 63), (2244, 63), (2239, 63), (2173, 63), (2092, 63), (2012, 63),
  (2003, 63), (1952, 63), (1949, 63), (2043, 63), (2069, 63)]

theorem witness6Part0 : walkM windows6Part0 5244876 (-606) = some (5286822, -679) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5286822` to `5328301`. -/
def windows6Part1 : List (ℕ × ℕ) :=
  [(2050, 63), (2021, 63), (2085, 63), (2148, 63), (2108, 63), (2126, 63), (2108, 63), (2058,
  63), (1951, 63), (1839, 63), (1816, 63), (1961, 63), (2080, 63), (2105, 63), (2098, 63),
  (2074, 63), (2203, 63), (2292, 63), (2205, 63), (2151, 63)]

theorem witness6Part1 : walkM windows6Part1 5286822 (-679) = some (5328301, -663) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
