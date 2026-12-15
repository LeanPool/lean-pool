/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 40 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `31822233` to `31904153`. -/
def windows40Part4 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness40Part4 : walkM windows40Part4 31822233 (-1123) = some (31904153, -1204) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `31904153` to `31986073`. -/
def windows40Part5 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness40Part5 : walkM windows40Part5 31904153 (-1204) = some (31986073, -1162) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
