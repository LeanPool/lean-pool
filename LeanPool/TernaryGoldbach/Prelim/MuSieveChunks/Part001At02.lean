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

/-- Window widths and logarithmic thresholds from `2652610` to `2709094`. -/
def windows1Part2 : List (ℕ × ℕ) :=
  [(2708, 59), (2827, 59), (2963, 59), (3058, 59), (3002, 59), (2948, 59), (2834, 59), (2772,
  59), (2844, 59), (2802, 59), (2713, 59), (2639, 59), (2665, 59), (2656, 59), (2597, 59),
  (2702, 59), (2846, 59), (2903, 59), (2968, 59), (3037, 59)]

theorem witness1Part2 : walkM windows1Part2 2652610 136 = some (2709094, -33) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `2709094` to `2766094`. -/
def windows1Part3 : List (ℕ × ℕ) :=
  [(2928, 59), (2939, 59), (2931, 59), (2873, 59), (2917, 59), (3040, 59), (3036, 59), (3030,
  59), (2989, 59), (2825, 59), (2852, 59), (2991, 59), (2916, 59), (2792, 59), (2769, 59),
  (2728, 59), (2603, 59), (2609, 59), (2588, 59), (2644, 59)]

theorem witness1Part3 : walkM windows1Part3 2709094 (-33) = some (2766094, 130) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
