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

/-- Window widths and logarithmic thresholds from `12348444` to `12417256`. -/
def windows16Part2 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4086, 68), (3880, 68), (3624, 68), (3531, 68), (3455,
  68), (3324, 68), (3261, 68), (3305, 68), (3190, 68), (3088, 68), (3101, 68), (3220, 68),
  (3247, 68), (3256, 68), (3137, 68), (2943, 68), (2876, 68)]

theorem witness16Part2 : walkM windows16Part2 12348444 (-626) = some (12417256, -1145) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12417256` to `12479754`. -/
def windows16Part3 : List (ℕ × ℕ) :=
  [(2890, 68), (2916, 68), (2878, 68), (2864, 68), (2885, 68), (2941, 68), (3007, 68), (2980,
  68), (2987, 68), (2985, 68), (3088, 68), (3213, 68), (3260, 68), (3290, 68), (3181, 68),
  (3159, 68), (3254, 68), (3470, 68), (3705, 68), (3545, 68)]

theorem witness16Part3 : walkM windows16Part3 12417256 (-1145) = some (12479754, -984) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
