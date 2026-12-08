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

/-- Window widths and logarithmic thresholds from `30523169` to `30604976`. -/
def windows38Part6 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4064, 73), (4015, 73), (4096, 73)]

theorem witness38Part6 : walkM windows38Part6 30523169 (-1746) = some (30604976, -1891) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `30604976` to `30678978`. -/
def windows38Part7 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4072, 73), (3961, 73), (3851, 73), (3846, 73), (3886,
  73), (3977, 73), (3999, 73), (3890, 73), (3700, 73), (3490, 73), (3393, 73), (3405, 73),
  (3371, 73), (3215, 73), (3186, 73), (3223, 73), (3249, 73)]

theorem witness38Part7 : walkM windows38Part7 30604976 (-1891) = some (30678978, -2146) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
