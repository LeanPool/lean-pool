/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 27 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `21676253` to `21758173`. -/
def windows27Part8 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness27Part8 : walkM windows27Part8 21676253 (-69) = some (21758173, -145) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `21758173` to `21840093`. -/
def windows27Part9 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness27Part9 : walkM windows27Part9 21758173 (-145) = some (21840093, -161) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
