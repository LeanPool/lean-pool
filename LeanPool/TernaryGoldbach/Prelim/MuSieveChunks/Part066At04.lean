/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 66 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `53077316` to `53159236`. -/
def windows66Part4 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness66Part4 : walkM windows66Part4 53077316 (-493) = some (53159236, -503) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `53159236` to `53241156`. -/
def windows66Part5 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness66Part5 : walkM windows66Part5 53159236 (-503) = some (53241156, -249) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
