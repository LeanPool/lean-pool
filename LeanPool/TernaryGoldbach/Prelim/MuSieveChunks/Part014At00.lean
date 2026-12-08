/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 14 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `10554112` to `10628653`. -/
def windows14Part0 : List (ℕ × ℕ) :=
  [(3473, 67), (3477, 67), (3504, 67), (3724, 67), (3938, 67), (3925, 67), (3873, 67), (3862,
  67), (3906, 67), (3915, 67), (3851, 67), (3842, 67), (3799, 67), (3785, 67), (3722, 67),
  (3461, 67), (3435, 67), (3617, 67), (3711, 67), (3721, 67)]

theorem witness14Part0 : walkM windows14Part0 10554112 800 = some (10628653, 720) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `10628653` to `10710136`. -/
def windows14Part1 : List (ℕ × ℕ) :=
  [(3804, 67), (3960, 67), (4087, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness14Part1 : walkM windows14Part1 10628653 720 = some (10710136, 357) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
