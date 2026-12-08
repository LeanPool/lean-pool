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

/-- Window widths and logarithmic thresholds from `2160534` to `2193673`. -/
def windows0Part0 : List (ℕ × ℕ) :=
  [(1243, 58), (1392, 58), (1439, 58), (1513, 58), (1588, 58), (1620, 58), (1597, 58), (1651,
  58), (1691, 58), (1710, 58), (1684, 58), (1647, 58), (1661, 58), (1670, 58), (1748, 58),
  (1816, 58), (1850, 58), (1927, 58), (1909, 58), (1783, 58)]

theorem witness0Part0 : walkM windows0Part0 2160534 (-498) = some (2193673, -319) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2193673` to `2237670`. -/
def windows0Part1 : List (ℕ × ℕ) :=
  [(1737, 58), (1784, 58), (1863, 58), (1923, 58), (1973, 58), (1985, 58), (2000, 58), (2006,
  58), (1945, 58), (1907, 58), (2105, 58), (2335, 58), (2493, 58), (2641, 58), (2692, 58),
  (2699, 58), (2604, 58), (2563, 58), (2445, 58), (2297, 58)]

theorem witness0Part1 : walkM windows0Part1 2193673 (-319) = some (2237670, -163) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
