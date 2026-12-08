/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 118 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `95675716` to `95757636`. -/
def windows118Part4 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness118Part4 : walkM windows118Part4 95675716 1608 = some (95757636, 1828) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `95757636` to `95839556`. -/
def windows118Part5 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness118Part5 : walkM windows118Part5 95757636 1828 = some (95839556, 1668) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
