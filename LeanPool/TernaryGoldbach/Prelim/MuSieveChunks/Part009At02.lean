/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 9 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `7124594` to `7171782`. -/
def windows9Part2 : List (ℕ × ℕ) :=
  [(1971, 65), (1955, 65), (1952, 65), (2120, 65), (2281, 65), (2340, 65), (2435, 65), (2510,
  65), (2495, 65), (2511, 65), (2566, 65), (2526, 65), (2442, 65), (2408, 65), (2354, 65),
  (2345, 65), (2541, 65), (2611, 65), (2476, 65), (2349, 65)]

theorem witness9Part2 : walkM windows9Part2 7124594 (-935) = some (7171782, -827) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7171782` to `7229484`. -/
def windows9Part3 : List (ℕ × ℕ) :=
  [(2448, 65), (2672, 65), (2752, 65), (2735, 65), (2701, 65), (2526, 65), (2473, 65), (2589,
  65), (2802, 65), (2938, 65), (2946, 65), (2930, 65), (2992, 65), (3131, 65), (3153, 65),
  (3162, 65), (3188, 65), (3242, 65), (3200, 65), (3122, 65)]

theorem witness9Part3 : walkM windows9Part3 7171782 (-827) = some (7229484, -578) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
