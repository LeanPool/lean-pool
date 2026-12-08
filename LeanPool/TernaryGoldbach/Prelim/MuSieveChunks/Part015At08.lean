/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 15 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `12020856` to `12102776`. -/
def windows15Part8 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness15Part8 : walkM windows15Part8 12020856 (-507) = some (12102776, -586) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `12102776` to `12184696`. -/
def windows15Part9 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness15Part9 : walkM windows15Part9 12102776 (-586) = some (12184696, -646) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
