/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 71 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `57337156` to `57419076`. -/
def windows71Part6 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness71Part6 : walkM windows71Part6 57337156 (-108) = some (57419076, -99) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `57419076` to `57500996`. -/
def windows71Part7 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness71Part7 : walkM windows71Part7 57419076 (-99) = some (57500996, -28) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
