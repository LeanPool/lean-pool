/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 12 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `9402717` to `9484637`. -/
def windows12Part2 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness12Part2 : walkM windows12Part2 9402717 (-187) = some (9484637, 35) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `9484637` to `9566557`. -/
def windows12Part3 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness12Part3 : walkM windows12Part3 9484637 35 = some (9566557, 75) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
