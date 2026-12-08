/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 3 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `3609317` to `3674660`. -/
def windows3Part2 : List (ℕ × ℕ) :=
  [(3184, 61), (3367, 61), (3492, 61), (3506, 61), (3556, 61), (3434, 61), (3478, 61), (3546,
  61), (3545, 61), (3551, 61), (3441, 61), (3291, 61), (3062, 61), (2971, 61), (2944, 61),
  (2820, 61), (2903, 61), (3028, 61), (3037, 61), (3187, 61)]

theorem witness3Part2 : walkM windows3Part2 3609317 131 = some (3674660, 89) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `3674660` to `3742337`. -/
def windows3Part3 : List (ℕ × ℕ) :=
  [(3313, 61), (3408, 61), (3580, 61), (3585, 61), (3488, 61), (3452, 61), (3406, 61), (3609,
  61), (3393, 61), (3418, 61), (3577, 61), (3604, 61), (3543, 61), (3489, 61), (3321, 61),
  (3115, 61), (3056, 61), (3055, 61), (3078, 61), (3187, 61)]

theorem witness3Part3 : walkM windows3Part3 3674660 89 = some (3742337, -129) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
