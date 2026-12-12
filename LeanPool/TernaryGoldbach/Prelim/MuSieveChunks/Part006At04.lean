/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 6 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5409868` to `5463676`. -/
def windows6Part4 : List (ℕ × ℕ) :=
  [(2601, 63), (2636, 63), (2704, 63), (2743, 63), (2690, 63), (2719, 63), (2729, 63), (2688,
  63), (2716, 63), (2750, 63), (2802, 63), (2866, 63), (2752, 63), (2717, 63), (2753, 63),
  (2727, 63), (2652, 63), (2599, 63), (2493, 63), (2471, 63)]

theorem witness6Part4 : walkM windows6Part4 5409868 (-544) = some (5463676, -585) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5463676` to `5519468`. -/
def windows6Part5 : List (ℕ × ℕ) :=
  [(2453, 63), (2437, 63), (2518, 63), (2608, 63), (2608, 63), (2776, 63), (2912, 63), (2990,
  63), (2968, 63), (2874, 63), (2865, 63), (2891, 63), (2881, 63), (2860, 63), (2897, 63),
  (2868, 63), (2790, 63), (2798, 63), (2836, 63), (2962, 63)]

theorem witness6Part5 : walkM windows6Part5 5463676 (-585) = some (5519468, -408) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
