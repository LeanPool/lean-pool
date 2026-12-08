/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 38 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `30195933` to `30277853`. -/
def windows38Part2 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness38Part2 : walkM windows38Part2 30195933 (-1542) = some (30277853, -1647) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `30277853` to `30359734`. -/
def windows38Part3 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4057, 73), (4096, 73)]

theorem witness38Part3 : walkM windows38Part3 30277853 (-1647) = some (30359734, -1874) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
