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

/-- Window widths and logarithmic thresholds from `6466754` to `6496614`. -/
def windows8Part0 : List (ℕ × ℕ) :=
  [(1687, 64), (1680, 64), (1709, 64), (1575, 64), (1488, 64), (1449, 64), (1394, 64), (1396,
  64), (1361, 64), (1361, 64), (1426, 64), (1496, 64), (1540, 64), (1500, 64), (1420, 64),
  (1417, 64), (1468, 64), (1448, 64), (1449, 64), (1596, 64)]

theorem witness8Part0 : walkM windows8Part0 6466754 931 = some (6496614, 945) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6496614` to `6534092`. -/
def windows8Part1 : List (ℕ × ℕ) :=
  [(1766, 64), (1913, 64), (1979, 64), (2005, 64), (1963, 64), (1912, 64), (1936, 64), (1877,
  64), (1875, 64), (1933, 64), (1980, 64), (1932, 64), (1787, 64), (1756, 64), (1781, 64),
  (1861, 64), (1830, 64), (1776, 64), (1816, 64), (1800, 64)]

theorem witness8Part1 : walkM windows8Part1 6496614 945 = some (6534092, 921) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
