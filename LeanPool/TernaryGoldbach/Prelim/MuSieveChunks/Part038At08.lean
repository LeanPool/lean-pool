/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 38 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `30678978` to `30745396`. -/
def windows38Part8 : List (ℕ × ℕ) :=
  [(3375, 73), (3480, 73), (3459, 73), (3414, 73), (3374, 73), (3408, 73), (3438, 73), (3406,
  73), (3428, 73), (3394, 73), (3443, 73), (3491, 73), (3318, 73), (3188, 73), (3218, 73),
  (3274, 73), (3267, 73), (3099, 73), (2974, 73), (2970, 73)]

theorem witness38Part8 : walkM windows38Part8 30678978 (-2146) = some (30745396, -2264) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `30745396` to `30802002`. -/
def windows38Part9 : List (ℕ × ℕ) :=
  [(3073, 73), (3264, 73), (3232, 73), (3129, 73), (3018, 73), (2886, 73), (2840, 73), (2854,
  73), (2674, 73), (2614, 73), (2666, 73), (2716, 73), (2651, 73), (2664, 73), (2839, 73),
  (3000, 73), (2849, 73), (2565, 73), (2542, 73), (2530, 73)]

theorem witness38Part9 : walkM windows38Part9 30745396 (-2264) = some (30802002, -2407) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
