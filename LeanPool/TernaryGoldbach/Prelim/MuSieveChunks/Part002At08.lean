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

/-- Window widths and logarithmic thresholds from `3404881` to `3448258`. -/
def windows2Part8 : List (ℕ × ℕ) :=
  [(2516, 60), (2556, 60), (2527, 60), (2460, 60), (2385, 60), (2331, 60), (2349, 60), (2303,
  60), (2164, 60), (2134, 60), (2195, 60), (2215, 60), (2209, 60), (2101, 60), (1907, 60),
  (1892, 60), (1935, 60), (1852, 60), (1713, 60), (1633, 60)]

theorem witness2Part8 : walkM windows2Part8 3404881 (-311) = some (3448258, -555) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3448258` to `3487438`. -/
def windows2Part9 : List (ℕ × ℕ) :=
  [(1718, 60), (1700, 60), (1778, 60), (1868, 60), (1806, 60), (1809, 60), (1843, 60), (1937,
  60), (1911, 60), (1805, 60), (1829, 60), (1924, 60), (1951, 60), (1909, 60), (1898, 60),
  (2000, 60), (2122, 60), (2291, 60), (2472, 60), (2609, 60)]

theorem witness2Part9 : walkM windows2Part9 3448258 (-555) = some (3487438, -260) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
