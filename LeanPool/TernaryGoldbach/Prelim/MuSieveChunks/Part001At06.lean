/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 1 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `2870152` to `2928780`. -/
def windows1Part6 : List (ℕ × ℕ) :=
  [(2618, 59), (2503, 59), (2531, 59), (2722, 59), (2838, 59), (2886, 59), (2915, 59), (2936,
  59), (2987, 59), (2981, 59), (2967, 59), (2977, 59), (2988, 59), (3033, 59), (3116, 59),
  (3136, 59), (3039, 59), (3185, 59), (3147, 59), (3123, 59)]

theorem witness1Part6 : walkM windows1Part6 2870152 (-147) = some (2928780, 53) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2928780` to `2990642`. -/
def windows1Part7 : List (ℕ × ℕ) :=
  [(3054, 59), (2996, 59), (3063, 59), (3193, 59), (3178, 59), (3102, 59), (3087, 59), (3188,
  59), (3143, 59), (3197, 59), (3109, 59), (3142, 59), (3157, 60), (3081, 60), (3116, 60),
  (3036, 60), (2994, 60), (3069, 60), (3068, 60), (2889, 60)]

theorem witness1Part7 : walkM windows1Part7 2928780 53 = some (2990642, 151) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
