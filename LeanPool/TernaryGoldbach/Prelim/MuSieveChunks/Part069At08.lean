/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 69 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `55862596` to `55944516`. -/
def windows69Part8 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness69Part8 : walkM windows69Part8 55862596 844 = some (55944516, 1016) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `55944516` to `56026436`. -/
def windows69Part9 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness69Part9 : walkM windows69Part9 55944516 1016 = some (56026436, 971) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
