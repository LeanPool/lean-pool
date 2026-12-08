/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 8 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `6614537` to `6671246`. -/
def windows8Part4 : List (ℕ × ℕ) :=
  [(2588, 64), (2709, 64), (2694, 64), (2653, 64), (2600, 64), (2533, 64), (2499, 64), (2483,
  64), (2548, 64), (2720, 64), (2882, 64), (2983, 64), (3036, 64), (3072, 64), (3144, 64),
  (3116, 64), (3036, 64), (3079, 64), (3174, 64), (3160, 64)]

theorem witness8Part4 : walkM windows8Part4 6614537 708 = some (6671246, 527) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6671246` to `6734290`. -/
def windows8Part5 : List (ℕ × ℕ) :=
  [(3170, 64), (3186, 64), (3076, 64), (2912, 64), (2744, 64), (2707, 64), (2847, 64), (2984,
  64), (3034, 64), (3004, 64), (2900, 64), (2979, 64), (3140, 64), (3229, 64), (3264, 64),
  (3342, 64), (3566, 64), (3695, 64), (3685, 64), (3580, 64)]

theorem witness8Part5 : walkM windows8Part5 6671246 527 = some (6734290, 430) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
