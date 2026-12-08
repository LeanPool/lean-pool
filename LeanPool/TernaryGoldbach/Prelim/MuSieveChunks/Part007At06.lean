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

/-- Window widths and logarithmic thresholds from `6235002` to `6308240`. -/
def windows7Part6 : List (ℕ × ℕ) :=
  [(3727, 64), (3664, 64), (3601, 64), (3459, 64), (3403, 64), (3481, 64), (3508, 64), (3577,
  64), (3612, 64), (3574, 64), (3654, 64), (3663, 64), (3521, 64), (3606, 64), (3666, 64),
  (3744, 64), (3836, 64), (3960, 64), (4035, 64), (3947, 64)]

theorem witness7Part6 : walkM windows7Part6 6235002 286 = some (6308240, 251) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6308240` to `6381894`. -/
def windows7Part7 : List (ℕ × ℕ) :=
  [(3922, 64), (3924, 64), (3976, 64), (4096, 64), (4096, 64), (4096, 64), (4026, 64), (3912,
  64), (3833, 64), (3715, 64), (3620, 64), (3565, 64), (3617, 64), (3630, 64), (3585, 64),
  (3361, 64), (3170, 64), (3194, 64), (3175, 64), (3141, 64)]

theorem witness7Part7 : walkM windows7Part7 6308240 251 = some (6381894, 475) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
