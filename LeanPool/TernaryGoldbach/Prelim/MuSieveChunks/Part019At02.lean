/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 19 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `14631133` to `14713053`. -/
def windows19Part2 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness19Part2 : walkM windows19Part2 14631133 383 = some (14713053, 632) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `14713053` to `14794973`. -/
def windows19Part3 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness19Part3 : walkM windows19Part3 14713053 632 = some (14794973, 443) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
