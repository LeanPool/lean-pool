/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 11 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `8638922` to `8713328`. -/
def windows11Part2 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (3956, 66), (3766, 66), (3862, 66), (3830,
  66), (3797, 66), (3937, 66), (3948, 66), (3783, 66), (3560, 66), (3464, 66), (3407, 66),
  (3420, 66), (3410, 66), (3358, 66), (3304, 66), (3220, 66)]

theorem witness11Part2 : walkM windows11Part2 8638922 (-334) = some (8713328, -718) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `8713328` to `8777238`. -/
def windows11Part3 : List (ℕ × ℕ) :=
  [(3160, 66), (3104, 66), (3014, 66), (2924, 66), (2891, 66), (2911, 66), (2882, 66), (3032,
  66), (3239, 66), (3277, 66), (3404, 66), (3491, 66), (3355, 66), (3328, 66), (3353, 66),
  (3295, 66), (3332, 66), (3365, 66), (3275, 66), (3278, 66)]

theorem witness11Part3 : walkM windows11Part3 8713328 (-718) = some (8777238, -681) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
