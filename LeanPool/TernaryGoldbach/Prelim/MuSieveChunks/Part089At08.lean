/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 89 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `72246596` to `72328516`. -/
def windows89Part8 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness89Part8 : walkM windows89Part8 72246596 (-2480) = some (72328516, -2729) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `72328516` to `72410436`. -/
def windows89Part9 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness89Part9 : walkM windows89Part9 72328516 (-2729) = some (72410436, -2877) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
