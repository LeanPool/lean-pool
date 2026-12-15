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

/-- Window widths and logarithmic thresholds from `5668737` to `5736685`. -/
def windows6Part8 : List (ℕ × ℕ) :=
  [(3483, 63), (3293, 63), (3235, 63), (3197, 63), (3128, 63), (3049, 63), (3067, 63), (3179,
  63), (3226, 63), (3279, 63), (3448, 63), (3463, 63), (3400, 63), (3496, 63), (3585, 63),
  (3711, 63), (3746, 63), (3747, 63), (3727, 63), (3489, 63)]

theorem witness6Part8 : walkM windows6Part8 5668737 280 = some (5736685, 343) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5736685` to `5799245`. -/
def windows6Part9 : List (ℕ × ℕ) :=
  [(3355, 63), (3470, 63), (3379, 63), (3180, 63), (3136, 63), (3155, 63), (3282, 63), (3280,
  63), (3244, 63), (3210, 63), (3220, 63), (3246, 63), (3128, 63), (3036, 63), (2972, 63),
  (2878, 63), (2849, 63), (2904, 63), (2784, 63), (2852, 63)]

theorem witness6Part9 : walkM windows6Part9 5736685 343 = some (5799245, 462) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
