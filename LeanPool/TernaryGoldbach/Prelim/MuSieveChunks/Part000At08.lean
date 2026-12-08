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

/-- Window widths and logarithmic thresholds from `2486877` to `2524921`. -/
def windows0Part8 : List (ℕ × ℕ) :=
  [(2003, 58), (2072, 58), (2030, 58), (2026, 58), (2000, 59), (1821, 59), (1688, 59), (1759,
  59), (1817, 59), (1829, 59), (1910, 59), (1902, 59), (1818, 59), (1925, 59), (2056, 59),
  (1985, 59), (1868, 59), (1803, 59), (1827, 59), (1905, 59)]

theorem witness0Part8 : walkM windows0Part8 2486877 307 = some (2524921, 313) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2524921` to `2559778`. -/
def windows0Part9 : List (ℕ × ℕ) :=
  [(1913, 59), (1836, 59), (1856, 59), (1846, 59), (1601, 59), (1525, 59), (1544, 59), (1555,
  59), (1692, 59), (1669, 59), (1600, 59), (1683, 59), (1711, 59), (1692, 59), (1740, 59),
  (1769, 59), (1843, 59), (1956, 59), (1942, 59), (1884, 59)]

theorem witness0Part9 : walkM windows0Part9 2524921 313 = some (2559778, 358) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
