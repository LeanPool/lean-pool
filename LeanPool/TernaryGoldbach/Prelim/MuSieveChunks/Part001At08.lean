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

/-- Window widths and logarithmic thresholds from `2990642` to `3041296`. -/
def windows1Part8 : List (ℕ × ℕ) :=
  [(2702, 60), (2664, 60), (2805, 60), (2849, 60), (2788, 60), (2760, 60), (2747, 60), (2731,
  60), (2704, 60), (2628, 60), (2481, 60), (2425, 60), (2352, 60), (2291, 60), (2311, 60),
  (2377, 60), (2400, 60), (2255, 60), (2172, 60), (2212, 60)]

theorem witness1Part8 : walkM windows1Part8 2990642 151 = some (3041296, 327) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3041296` to `3084786`. -/
def windows1Part9 : List (ℕ × ℕ) :=
  [(2257, 60), (2312, 60), (2205, 60), (2106, 60), (2052, 60), (2062, 60), (2012, 60), (1958,
  60), (1926, 60), (1971, 60), (2015, 60), (1989, 60), (2036, 60), (2144, 60), (2220, 60),
  (2316, 60), (2380, 60), (2415, 60), (2529, 60), (2585, 60)]

theorem witness1Part9 : walkM windows1Part9 3041296 327 = some (3084786, 217) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
