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

/-- Window widths and logarithmic thresholds from `5328301` to `5368192`. -/
def windows6Part2 : List (ℕ × ℕ) :=
  [(2185, 63), (2195, 63), (2100, 63), (2049, 63), (1999, 63), (1872, 63), (1763, 63), (1721,
  63), (1747, 63), (1821, 63), (1853, 63), (1983, 63), (2127, 63), (2132, 63), (2028, 63),
  (2030, 63), (2048, 63), (2111, 63), (2117, 63), (2010, 63)]

theorem witness6Part2 : walkM windows6Part2 5328301 (-663) = some (5368192, -739) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5368192` to `5409868`. -/
def windows6Part3 : List (ℕ × ℕ) :=
  [(1906, 63), (1940, 63), (1940, 63), (1926, 63), (1965, 63), (2000, 63), (1991, 63), (1898,
  63), (1786, 63), (1849, 63), (1953, 63), (1931, 63), (1932, 63), (2008, 63), (2215, 63),
  (2372, 63), (2477, 63), (2559, 63), (2508, 63), (2520, 63)]

theorem witness6Part3 : walkM windows6Part3 5368192 (-739) = some (5409868, -544) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
