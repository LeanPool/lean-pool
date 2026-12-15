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

/-- Window widths and logarithmic thresholds from `10325560` to `10373422`. -/
def windows13Part6 : List (ℕ × ℕ) :=
  [(2312, 67), (2456, 67), (2434, 67), (2476, 67), (2464, 67), (2411, 67), (2471, 67), (2460,
  67), (2358, 67), (2334, 67), (2273, 67), (2223, 67), (2200, 67), (2228, 67), (2353, 67),
  (2487, 67), (2460, 67), (2420, 67), (2492, 67), (2550, 67)]

theorem witness13Part6 : walkM windows13Part6 10325560 1170 = some (10373422, 1083) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10373422` to `10426772`. -/
def windows13Part7 : List (ℕ × ℕ) :=
  [(2496, 67), (2567, 67), (2635, 67), (2606, 67), (2724, 67), (2786, 67), (2752, 67), (2798,
  67), (2830, 67), (2750, 67), (2780, 67), (2724, 67), (2564, 67), (2494, 67), (2558, 67),
  (2686, 67), (2753, 67), (2715, 67), (2590, 67), (2542, 67)]

theorem witness13Part7 : walkM windows13Part7 10373422 1083 = some (10426772, 1070) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
