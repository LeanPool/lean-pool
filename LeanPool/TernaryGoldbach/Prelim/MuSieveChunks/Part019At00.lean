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

/-- Window widths and logarithmic thresholds from `14467293` to `14549213`. -/
def windows19Part0 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness19Part0 : walkM windows19Part0 14467293 256 = some (14549213, 439) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `14549213` to `14631133`. -/
def windows19Part1 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness19Part1 : walkM windows19Part1 14549213 439 = some (14631133, 383) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
