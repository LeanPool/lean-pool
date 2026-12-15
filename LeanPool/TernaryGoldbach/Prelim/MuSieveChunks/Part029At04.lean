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

/-- Window widths and logarithmic thresholds from `22986973` to `23068893`. -/
def windows29Part4 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness29Part4 : walkM windows29Part4 22986973 171 = some (23068893, 167) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `23068893` to `23150813`. -/
def windows29Part5 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness29Part5 : walkM windows29Part5 23068893 167 = some (23150813, 355) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
