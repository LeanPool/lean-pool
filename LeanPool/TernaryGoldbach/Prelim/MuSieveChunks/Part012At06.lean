/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 12 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `9730397` to `9811990`. -/
def windows12Part6 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4045, 66), (4096, 66),
  (4096, 66), (4096, 66), (3938, 66), (4006, 66), (4068, 66)]

theorem witness12Part6 : walkM windows12Part6 9730397 262 = some (9811990, 567) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `9811990` to `9885796`. -/
def windows12Part7 : List (ℕ × ℕ) :=
  [(3930, 66), (3825, 66), (4025, 66), (3988, 66), (3804, 66), (3796, 66), (3706, 66), (3609,
  66), (3685, 66), (3650, 66), (3522, 66), (3518, 66), (3629, 66), (3771, 66), (3758, 66),
  (3575, 66), (3583, 66), (3505, 66), (3421, 66), (3506, 66)]

theorem witness12Part7 : walkM windows12Part7 9811990 567 = some (9885796, 711) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
