/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 7 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `5920210` to `5998313`. -/
def windows7Part2 : List (ℕ × ℕ) :=
  [(3846, 63), (3972, 63), (4018, 63), (4084, 64), (4096, 64), (4088, 64), (4096, 64), (4074,
  64), (4077, 64), (3952, 64), (3764, 64), (3663, 64), (3538, 64), (3616, 64), (3791, 64),
  (3876, 64), (3947, 64), (3989, 64), (3924, 64), (3692, 64)]

theorem witness7Part2 : walkM windows7Part2 5920210 248 = some (5998313, 324) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `5998313` to `6076878`. -/
def windows7Part3 : List (ℕ × ℕ) :=
  [(3629, 64), (3872, 64), (4092, 64), (4096, 64), (4096, 64), (4096, 64), (4095, 64), (4096,
  64), (4096, 64), (4013, 64), (3868, 64), (3814, 64), (3772, 64), (3789, 64), (3904, 64),
  (3892, 64), (3812, 64), (3747, 64), (3813, 64), (3973, 64)]

theorem witness7Part3 : walkM windows7Part3 5998313 324 = some (6076878, 188) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
