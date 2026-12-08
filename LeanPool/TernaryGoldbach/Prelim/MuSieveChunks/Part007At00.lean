/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 7 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5799245` to `5856501`. -/
def windows7Part0 : List (ℕ × ℕ) :=
  [(2924, 63), (2871, 63), (2961, 63), (2963, 63), (2932, 63), (2917, 63), (2876, 63), (2859,
  63), (2797, 63), (2723, 63), (2762, 63), (2858, 63), (2929, 63), (2952, 63), (2840, 63),
  (2696, 63), (2736, 63), (2864, 63), (2865, 63), (2931, 63)]

theorem witness7Part0 : walkM windows7Part0 5799245 462 = some (5856501, 462) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5856501` to `5920210`. -/
def windows7Part1 : List (ℕ × ℕ) :=
  [(3004, 63), (2951, 63), (2894, 63), (2936, 63), (3055, 63), (3091, 63), (3025, 63), (2879,
  63), (2868, 63), (3069, 63), (3168, 63), (3275, 63), (3450, 63), (3463, 63), (3356, 63),
  (3331, 63), (3298, 63), (3336, 63), (3544, 63), (3716, 63)]

theorem witness7Part1 : walkM windows7Part1 5856501 462 = some (5920210, 248) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
