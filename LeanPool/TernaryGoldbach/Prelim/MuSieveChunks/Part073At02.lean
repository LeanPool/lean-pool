/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 73 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `58647876` to `58729796`. -/
def windows73Part2 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness73Part2 : walkM windows73Part2 58647876 280 = some (58729796, 540) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `58729796` to `58811716`. -/
def windows73Part3 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness73Part3 : walkM windows73Part3 58729796 540 = some (58811716, 222) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
