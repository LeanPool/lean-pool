/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 5 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5136532` to `5196292`. -/
def windows5Part8 : List (ℕ × ℕ) :=
  [(2858, 63), (2742, 63), (2752, 63), (2914, 63), (3100, 63), (3147, 63), (3099, 63), (3033,
  63), (2985, 63), (2971, 63), (2973, 63), (2962, 63), (2908, 63), (2913, 63), (3045, 63),
  (3102, 63), (3053, 63), (3087, 63), (3100, 63), (3016, 63)]

theorem witness5Part8 : walkM windows5Part8 5136532 (-426) = some (5196292, -416) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5196292` to `5244876`. -/
def windows5Part9 : List (ℕ × ℕ) :=
  [(2874, 63), (2854, 63), (2785, 63), (2637, 63), (2560, 63), (2504, 63), (2391, 63), (2349,
  63), (2394, 63), (2297, 63), (2235, 63), (2246, 63), (2264, 63), (2346, 63), (2341, 63),
  (2336, 63), (2297, 63), (2263, 63), (2295, 63), (2316, 63)]

theorem witness5Part9 : walkM windows5Part9 5196292 (-416) = some (5244876, -606) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
