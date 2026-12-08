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

/-- Window widths and logarithmic thresholds from `8475082` to `8557002`. -/
def windows11Part0 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part0 : walkM windows11Part0 8475082 199 = some (8557002, 86) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `8557002` to `8638922`. -/
def windows11Part1 : List (ℕ × ℕ) :=
  [(4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096,
  66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66),
  (4096, 66), (4096, 66), (4096, 66), (4096, 66), (4096, 66)]

theorem witness11Part1 : walkM windows11Part1 8557002 86 = some (8638922, -334) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
