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

/-- Window widths and logarithmic thresholds from `2325468` to `2373456`. -/
def windows0Part4 : List (ℕ × ℕ) :=
  [(2805, 58), (2788, 58), (2796, 58), (2761, 58), (2600, 58), (2564, 58), (2630, 58), (2520,
  58), (2464, 58), (2458, 58), (2379, 58), (2269, 58), (2224, 58), (2227, 58), (2208, 58),
  (2224, 58), (2121, 58), (1994, 58), (1928, 58), (2028, 58)]

theorem witness0Part4 : walkM windows0Part4 2325468 6 = some (2373456, 223) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2373456` to `2411421`. -/
def windows0Part5 : List (ℕ × ℕ) :=
  [(2065, 58), (1933, 58), (1847, 58), (1865, 58), (1923, 58), (1889, 58), (1819, 58), (1868,
  58), (1893, 58), (1850, 58), (1813, 58), (1717, 58), (1790, 58), (1980, 58), (2070, 58),
  (2068, 58), (1936, 58), (1908, 58), (1896, 58), (1835, 58)]

theorem witness0Part5 : walkM windows0Part5 2373456 223 = some (2411421, 327) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
