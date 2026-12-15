/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 0 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `2237670` to `2280588`. -/
def windows0Part2 : List (ℕ × ℕ) :=
  [(2238, 58), (2228, 58), (2240, 58), (2094, 58), (2040, 58), (2126, 58), (2105, 58), (2200,
  58), (2221, 58), (2252, 58), (2318, 58), (2304, 58), (2292, 58), (2228, 58), (2189, 58),
  (2093, 58), (1987, 58), (1929, 58), (1882, 58), (1952, 58)]

theorem witness0Part2 : walkM windows0Part2 2237670 (-163) = some (2280588, -250) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2280588` to `2325468`. -/
def windows0Part3 : List (ℕ × ℕ) :=
  [(2077, 58), (2223, 58), (2304, 58), (2208, 58), (2086, 58), (2078, 58), (2252, 58), (2316,
  58), (2181, 58), (2101, 58), (2066, 58), (2130, 58), (2182, 58), (2084, 58), (2230, 58),
  (2335, 58), (2347, 58), (2394, 58), (2524, 58), (2762, 58)]

theorem witness0Part3 : walkM windows0Part3 2280588 (-250) = some (2325468, 6) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
