/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 2 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `3253865` to `3283022`. -/
def windows2Part4 : List (ℕ × ℕ) :=
  [(1319, 60), (1452, 60), (1440, 60), (1470, 60), (1415, 60), (1253, 60), (1354, 60), (1461,
  60), (1531, 60), (1532, 60), (1514, 60), (1552, 60), (1552, 60), (1594, 60), (1589, 60),
  (1503, 60), (1414, 60), (1391, 60), (1391, 60), (1430, 60)]

theorem witness2Part4 : walkM windows2Part4 3253865 (-654) = some (3283022, -574) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3283022` to `3313776`. -/
def windows2Part5 : List (ℕ × ℕ) :=
  [(1511, 60), (1551, 60), (1604, 60), (1569, 60), (1431, 60), (1378, 60), (1380, 60), (1391,
  60), (1411, 60), (1386, 60), (1392, 60), (1544, 60), (1688, 60), (1640, 60), (1615, 60),
  (1623, 60), (1590, 60), (1646, 60), (1680, 60), (1724, 60)]

theorem witness2Part5 : walkM windows2Part5 3283022 (-574) = some (3313776, -508) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
