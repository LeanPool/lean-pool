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

/-- Window widths and logarithmic thresholds from `2411421` to `2449345`. -/
def windows0Part6 : List (ℕ × ℕ) :=
  [(1884, 58), (1888, 58), (1876, 58), (1967, 58), (2045, 58), (2077, 58), (2092, 58), (2115,
  58), (2069, 58), (1963, 58), (1928, 58), (1919, 58), (1813, 58), (1719, 58), (1669, 58),
  (1655, 58), (1692, 58), (1798, 58), (1863, 58), (1892, 58)]

theorem witness0Part6 : walkM windows0Part6 2411421 327 = some (2449345, 305) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2449345` to `2486877`. -/
def windows0Part7 : List (ℕ × ℕ) :=
  [(1847, 58), (1789, 58), (1829, 58), (1850, 58), (1906, 58), (1903, 58), (1913, 58), (1900,
  58), (1890, 58), (1912, 58), (1958, 58), (1986, 58), (2052, 58), (2058, 58), (1896, 58),
  (1742, 58), (1696, 58), (1713, 58), (1799, 58), (1893, 58)]

theorem witness0Part7 : walkM windows0Part7 2449345 305 = some (2486877, 307) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
