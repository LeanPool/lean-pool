/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 17 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `12888117` to `12940809`. -/
def windows17Part0 : List (ℕ × ℕ) :=
  [(2349, 68), (2370, 68), (2302, 68), (2219, 68), (2268, 68), (2444, 68), (2633, 68), (2704,
  68), (2714, 68), (2666, 68), (2566, 68), (2529, 68), (2601, 68), (2823, 68), (2965, 68),
  (2919, 68), (2857, 68), (2864, 68), (2910, 68), (2989, 68)]

theorem witness17Part0 : walkM windows17Part0 12888117 (-1335) = some (12940809, -1121) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12940809` to `13003565`. -/
def windows17Part1 : List (ℕ × ℕ) :=
  [(3076, 68), (2997, 68), (2922, 68), (2894, 68), (2802, 68), (2857, 68), (2944, 68), (2981,
  68), (2991, 68), (2937, 68), (3023, 68), (3027, 68), (2952, 68), (3142, 68), (3362, 68),
  (3432, 68), (3472, 68), (3590, 68), (3682, 68), (3673, 68)]

theorem witness17Part1 : walkM windows17Part1 12940809 (-1121) = some (13003565, -945) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
