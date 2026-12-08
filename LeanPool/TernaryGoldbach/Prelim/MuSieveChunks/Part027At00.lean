/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 27 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `21020893` to `21102813`. -/
def windows27Part0 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness27Part0 : walkM windows27Part0 21020893 (-344) = some (21102813, -82) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `21102813` to `21184733`. -/
def windows27Part1 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness27Part1 : walkM windows27Part1 21102813 (-82) = some (21184733, 132) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
