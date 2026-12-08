/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 22 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `17088733` to `17170653`. -/
def windows22Part2 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness22Part2 : walkM windows22Part2 17088733 (-333) = some (17170653, -51) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `17170653` to `17252573`. -/
def windows22Part3 : List (ℕ × ℕ) :=
  [(4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096,
  70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70),
  (4096, 70), (4096, 70), (4096, 70), (4096, 70), (4096, 70)]

theorem witness22Part3 : walkM windows22Part3 17170653 (-51) = some (17252573, 196) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
