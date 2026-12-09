/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 74 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `59630916` to `59712836`. -/
def windows74Part4 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness74Part4 : walkM windows74Part4 59630916 127 = some (59712836, 354) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `59712836` to `59794756`. -/
def windows74Part5 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness74Part5 : walkM windows74Part5 59712836 354 = some (59794756, 686) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
