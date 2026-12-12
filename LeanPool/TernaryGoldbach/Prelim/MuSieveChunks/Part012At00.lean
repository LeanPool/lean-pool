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

/-- Window widths and logarithmic thresholds from `9238877` to `9320797`. -/
def windows12Part0 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness12Part0 : walkM windows12Part0 9238877 (-386) = some (9320797, -485) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `9320797` to `9402717`. -/
def windows12Part1 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness12Part1 : walkM windows12Part1 9320797 (-485) = some (9402717, -187) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
