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

/-- Window widths and logarithmic thresholds from `10120178` to `10178218`. -/
def windows13Part2 : List (ℕ × ℕ) :=
  [(2875, 67), (3032, 67), (3125, 67), (3122, 67), (3045, 67), (3136, 67), (3197, 67), (3204,
  67), (3243, 67), (3265, 67), (3147, 67), (3011, 67), (2936, 67), (2802, 67), (2628, 67),
  (2512, 67), (2467, 67), (2433, 67), (2364, 67), (2496, 67)]

theorem witness13Part2 : walkM windows13Part2 10120178 973 = some (10178218, 1032) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10178218` to `10224448`. -/
def windows13Part3 : List (ℕ × ℕ) :=
  [(2535, 67), (2460, 67), (2453, 67), (2347, 67), (2192, 67), (2107, 67), (2021, 67), (1997,
  67), (2116, 67), (2231, 67), (2213, 67), (2282, 67), (2373, 67), (2305, 67), (2310, 67),
  (2402, 67), (2496, 67), (2482, 67), (2438, 67), (2470, 67)]

theorem witness13Part3 : walkM windows13Part3 10178218 1032 = some (10224448, 1062) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
