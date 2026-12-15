/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 11 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `9075037` to `9156957`. -/
def windows11Part8 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part8 : walkM windows11Part8 9075037 (-382) = some (9156957, -360) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `9156957` to `9238877`. -/
def windows11Part9 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part9 : walkM windows11Part9 9156957 (-360) = some (9238877, -386) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
