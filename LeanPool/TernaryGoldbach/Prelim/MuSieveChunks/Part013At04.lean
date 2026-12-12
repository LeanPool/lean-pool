/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 13 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `10224448` to `10274716`. -/
def windows13Part4 : List (ℕ × ℕ) :=
  [(2532, 67), (2577, 67), (2553, 67), (2582, 67), (2685, 67), (2649, 67), (2563, 67), (2543,
  67), (2554, 67), (2416, 67), (2366, 67), (2404, 67), (2293, 67), (2325, 67), (2420, 67),
  (2543, 67), (2580, 67), (2583, 67), (2548, 67), (2552, 67)]

theorem witness13Part4 : walkM windows13Part4 10224448 1062 = some (10274716, 1036) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10274716` to `10325560`. -/
def windows13Part5 : List (ℕ × ℕ) :=
  [(2600, 67), (2529, 67), (2469, 67), (2470, 67), (2470, 67), (2515, 67), (2572, 67), (2663,
  67), (2726, 67), (2776, 67), (2703, 67), (2667, 67), (2653, 67), (2583, 67), (2502, 67),
  (2499, 67), (2528, 67), (2427, 67), (2262, 67), (2230, 67)]

theorem witness13Part5 : walkM windows13Part5 10274716 1036 = some (10325560, 1170) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
