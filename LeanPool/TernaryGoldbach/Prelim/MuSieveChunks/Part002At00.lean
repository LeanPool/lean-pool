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

/-- Window widths and logarithmic thresholds from `3084786` to `3142593`. -/
def windows2Part0 : List (ℕ × ℕ) :=
  [(2532, 60), (2582, 60), (2653, 60), (2617, 60), (2668, 60), (2671, 60), (2633, 60), (2680,
  60), (2826, 60), (2884, 60), (2865, 60), (2975, 60), (3078, 60), (3118, 60), (3141, 60),
  (3179, 60), (3188, 60), (3245, 60), (3180, 60), (3092, 60)]

theorem witness2Part0 : walkM windows2Part0 3084786 217 = some (3142593, -61) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3142593` to `3196714`. -/
def windows2Part1 : List (ℕ × ℕ) :=
  [(3184, 60), (3249, 60), (3212, 60), (3047, 60), (2952, 60), (2936, 60), (2948, 60), (2849,
  60), (2763, 60), (2696, 60), (2549, 60), (2478, 60), (2542, 60), (2628, 60), (2538, 60),
  (2366, 60), (2359, 60), (2421, 60), (2303, 60), (2101, 60)]

theorem witness2Part1 : walkM windows2Part1 3142593 (-61) = some (3196714, -391) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
