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

/-- Window widths and logarithmic thresholds from `4696573` to `4773057`. -/
def windows5Part0 : List (ℕ × ℕ) :=
  [(3884, 62), (3841, 62), (3815, 62), (3799, 62), (3850, 62), (3943, 62), (4033, 62), (4027,
  62), (4032, 62), (3919, 62), (3664, 62), (3573, 62), (3607, 62), (3626, 62), (3824, 62),
  (3927, 62), (3717, 62), (3740, 62), (3803, 62), (3860, 62)]

theorem witness5Part0 : walkM windows5Part0 4696573 (-59) = some (4773057, -41) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4773057` to `4847657`. -/
def windows5Part1 : List (ℕ × ℕ) :=
  [(3960, 62), (3967, 62), (3880, 62), (3726, 62), (3672, 62), (3784, 62), (4008, 62), (3886,
  62), (3698, 62), (3756, 62), (3951, 62), (3919, 62), (3734, 62), (3738, 62), (3640, 62),
  (3574, 62), (3511, 62), (3351, 62), (3369, 62), (3476, 62)]

theorem witness5Part1 : walkM windows5Part1 4773057 (-41) = some (4847657, -186) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
