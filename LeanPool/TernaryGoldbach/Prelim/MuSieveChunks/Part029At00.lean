/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 29 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `22659293` to `22741213`. -/
def windows29Part0 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness29Part0 : walkM windows29Part0 22659293 500 = some (22741213, 56) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `22741213` to `22823133`. -/
def windows29Part1 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness29Part1 : walkM windows29Part1 22741213 56 = some (22823133, 300) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
