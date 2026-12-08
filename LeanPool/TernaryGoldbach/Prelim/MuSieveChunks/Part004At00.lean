/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 4 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4133656` to `4193409`. -/
def windows4Part0 : List (ℕ × ℕ) :=
  [(2736, 61), (2622, 61), (2616, 61), (2682, 61), (2685, 61), (2843, 61), (3086, 61), (3134,
  61), (3129, 61), (3097, 61), (3098, 61), (3053, 61), (3052, 61), (3161, 61), (3126, 61),
  (3078, 61), (3084, 61), (3088, 61), (3158, 61), (3225, 61)]

theorem witness4Part0 : walkM windows4Part0 4133656 304 = some (4193409, 189) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4193409` to `4252142`. -/
def windows4Part1 : List (ℕ × ℕ) :=
  [(3132, 61), (2953, 62), (2883, 62), (3028, 62), (3080, 62), (3060, 62), (3067, 62), (2968,
  62), (2808, 62), (2684, 62), (2674, 62), (2746, 62), (2846, 62), (2955, 62), (2908, 62),
  (2783, 62), (2861, 62), (3013, 62), (3106, 62), (3178, 62)]

theorem witness4Part1 : walkM windows4Part1 4193409 189 = some (4252142, 208) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
