/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 44 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `35252904` to `35325022`. -/
def windows44Part6 : List (ℕ × ℕ) :=
  [(3354, 74), (3478, 74), (3600, 74), (3612, 74), (3510, 74), (3463, 74), (3389, 74), (3372,
  74), (3455, 74), (3561, 74), (3684, 74), (3698, 74), (3660, 74), (3746, 74), (3647, 74),
  (3561, 74), (3714, 74), (3774, 74), (3891, 74), (3949, 74)]

theorem witness44Part6 : walkM windows44Part6 35252904 2395 = some (35325022, 2205) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `35325022` to `35402980`. -/
def windows44Part7 : List (ℕ × ℕ) :=
  [(4074, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (3938, 74), (3816, 74), (3870, 74), (3978, 74), (3899, 74), (3716, 74), (3683, 74),
  (3774, 74), (3728, 74), (3618, 74), (3557, 74), (3635, 74)]

theorem witness44Part7 : walkM windows44Part7 35325022 2205 = some (35402980, 2261) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
