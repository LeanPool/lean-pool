/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 5 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4847657` to `4911981`. -/
def windows5Part2 : List (ℕ × ℕ) :=
  [(3501, 62), (3446, 62), (3596, 62), (3668, 62), (3616, 62), (3426, 62), (3240, 62), (3234,
  62), (3278, 62), (3316, 62), (3316, 62), (3254, 62), (3168, 62), (3042, 62), (3010, 62),
  (2842, 62), (2703, 62), (2869, 62), (2952, 62), (2847, 62)]

theorem witness5Part2 : walkM windows5Part2 4847657 (-186) = some (4911981, -404) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4911981` to `4959230`. -/
def windows5Part3 : List (ℕ × ℕ) :=
  [(2739, 62), (2714, 62), (2711, 62), (2609, 62), (2528, 62), (2420, 62), (2483, 62), (2520,
  62), (2436, 62), (2376, 62), (2299, 62), (2294, 62), (2298, 62), (2248, 62), (2208, 62),
  (2202, 62), (2170, 62), (2068, 62), (1969, 62), (1957, 62)]

theorem witness5Part3 : walkM windows5Part3 4911981 (-404) = some (4959230, -669) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
