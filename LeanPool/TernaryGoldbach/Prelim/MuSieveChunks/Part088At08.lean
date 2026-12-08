/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 88 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `71427396` to `71509316`. -/
def windows88Part8 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness88Part8 : walkM windows88Part8 71427396 (-2315) = some (71509316, -2323) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `71509316` to `71591236`. -/
def windows88Part9 : List (ℕ × ℕ) :=
  [(4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096,
  78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78),
  (4096, 78), (4096, 78), (4096, 78), (4096, 78), (4096, 78)]

theorem witness88Part9 : walkM windows88Part9 71509316 (-2323) = some (71591236, -2399) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
