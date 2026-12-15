/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 4 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4252142` to `4312132`. -/
def windows4Part2 : List (ℕ × ℕ) :=
  [(3288, 62), (3371, 62), (3385, 62), (3339, 62), (3340, 62), (3413, 62), (3455, 62), (3308,
  62), (3165, 62), (3111, 62), (2995, 62), (2902, 62), (2774, 62), (2693, 62), (2575, 62),
  (2613, 62), (2683, 62), (2592, 62), (2537, 62), (2451, 62)]

theorem witness4Part2 : walkM windows4Part2 4252142 208 = some (4312132, 463) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4312132` to `4356154`. -/
def windows4Part3 : List (ℕ × ℕ) :=
  [(2381, 62), (2319, 62), (2233, 62), (2179, 62), (2056, 62), (1970, 62), (2122, 62), (2206,
  62), (2192, 62), (2268, 62), (2252, 62), (2250, 62), (2329, 62), (2307, 62), (2214, 62),
  (2107, 62), (2095, 62), (2138, 62), (2191, 62), (2213, 62)]

theorem witness4Part3 : walkM windows4Part3 4312132 463 = some (4356154, 533) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
