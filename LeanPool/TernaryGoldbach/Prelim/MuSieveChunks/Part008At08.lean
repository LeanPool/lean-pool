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

/-- Window widths and logarithmic thresholds from `6869014` to `6948309`. -/
def windows8Part8 : List (ℕ × ℕ) :=
  [(3758, 64), (3573, 64), (3589, 64), (3806, 64), (3989, 64), (4005, 64), (4010, 64), (4013,
  64), (3880, 64), (3884, 64), (3963, 64), (4057, 64), (4096, 64), (4096, 64), (4096, 64),
  (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64)]

theorem witness8Part8 : walkM windows8Part8 6869014 318 = some (6948309, 68) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `6948309` to `7029704`. -/
def windows8Part9 : List (ℕ × ℕ) :=
  [(4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4044, 64), (3960,
  64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64), (4096, 64),
  (4096, 64), (4081, 64), (4006, 64), (3996, 64), (3964, 64)]

theorem witness8Part9 : walkM windows8Part9 6948309 68 = some (7029704, -326) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
