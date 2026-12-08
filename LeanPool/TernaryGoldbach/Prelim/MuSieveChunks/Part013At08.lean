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

/-- Window widths and logarithmic thresholds from `10426772` to `10486054`. -/
def windows13Part8 : List (ℕ × ℕ) :=
  [(2561, 67), (2651, 67), (2734, 67), (2719, 67), (2781, 67), (2794, 67), (2833, 67), (3053,
  67), (3146, 67), (3178, 67), (3250, 67), (3164, 67), (3033, 67), (3015, 67), (3072, 67),
  (3126, 67), (3075, 67), (2981, 67), (3006, 67), (3110, 67)]

theorem witness13Part8 : walkM windows13Part8 10426772 1070 = some (10486054, 888) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10486054` to `10554112`. -/
def windows13Part9 : List (ℕ × ℕ) :=
  [(3152, 67), (3291, 67), (3423, 67), (3318, 67), (3263, 67), (3319, 67), (3348, 67), (3330,
  67), (3436, 67), (3566, 67), (3597, 67), (3585, 67), (3519, 67), (3455, 67), (3490, 67),
  (3471, 67), (3371, 67), (3328, 67), (3352, 67), (3444, 67)]

theorem witness13Part9 : walkM windows13Part9 10486054 888 = some (10554112, 800) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
