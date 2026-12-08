/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 32 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `25772253` to `25854173`. -/
def windows32Part8 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness32Part8 : walkM windows32Part8 25772253 1167 = some (25854173, 1042) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `25854173` to `25936093`. -/
def windows32Part9 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness32Part9 : walkM windows32Part9 25854173 1042 = some (25936093, 952) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
