/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 13 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `10007948` to `10059570`. -/
def windows13Part0 : List (ℕ × ℕ) :=
  [(2538, 67), (2491, 67), (2457, 67), (2506, 67), (2493, 67), (2475, 67), (2502, 67), (2475,
  67), (2444, 67), (2452, 67), (2532, 67), (2631, 67), (2637, 67), (2636, 67), (2705, 67),
  (2738, 67), (2720, 67), (2698, 67), (2744, 67), (2748, 67)]

theorem witness13Part0 : walkM windows13Part0 10007948 1043 = some (10059570, 996) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10059570` to `10120178`. -/
def windows13Part1 : List (ℕ × ℕ) :=
  [(2750, 67), (2858, 67), (2819, 67), (2828, 67), (2801, 67), (2707, 67), (2849, 67), (3083,
  67), (3216, 67), (3308, 67), (3340, 67), (3405, 67), (3519, 67), (3452, 67), (3212, 67),
  (2977, 67), (2995, 67), (2949, 67), (2796, 67), (2744, 67)]

theorem witness13Part1 : walkM windows13Part1 10059570 996 = some (10120178, 973) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
