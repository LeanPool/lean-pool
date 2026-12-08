/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 16 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `12776761` to `12837309`. -/
def windows16Part8 : List (ℕ × ℕ) :=
  [(2929, 68), (2927, 68), (2995, 68), (2978, 68), (3080, 68), (3050, 68), (2900, 68), (2916,
  68), (2942, 68), (2932, 68), (3062, 68), (3058, 68), (3012, 68), (3062, 68), (3153, 68),
  (3227, 68), (3169, 68), (3040, 68), (3057, 68), (3059, 68)]

theorem witness16Part8 : walkM windows16Part8 12776761 (-1122) = some (12837309, -1134) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12837309` to `12888117`. -/
def windows16Part9 : List (ℕ × ℕ) :=
  [(3011, 68), (2945, 68), (2945, 68), (3048, 68), (2962, 68), (2802, 68), (2734, 68), (2616,
  68), (2525, 68), (2443, 68), (2374, 68), (2302, 68), (2181, 68), (2107, 68), (2161, 68),
  (2295, 68), (2406, 68), (2300, 68), (2294, 68), (2357, 68)]

theorem witness16Part9 : walkM windows16Part9 12837309 (-1134) = some (12888117, -1335) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
