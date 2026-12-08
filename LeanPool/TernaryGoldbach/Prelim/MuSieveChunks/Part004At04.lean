/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 4 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `4356154` to `4398034`. -/
def windows4Part4 : List (ℕ × ℕ) :=
  [(2162, 62), (2172, 62), (2148, 62), (2032, 62), (1990, 62), (2011, 62), (2001, 62), (2066,
  62), (2189, 62), (2177, 62), (2131, 62), (2099, 62), (2100, 62), (2148, 62), (2105, 62),
  (2011, 62), (2021, 62), (2085, 62), (2102, 62), (2130, 62)]

theorem witness4Part4 : walkM windows4Part4 4356154 533 = some (4398034, 536) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `4398034` to `4451640`. -/
def windows4Part5 : List (ℕ × ℕ) :=
  [(2126, 62), (2044, 62), (2126, 62), (2234, 62), (2241, 62), (2377, 62), (2571, 62), (2643,
  62), (2609, 62), (2468, 62), (2455, 62), (2641, 62), (2839, 62), (2960, 62), (2942, 62),
  (3076, 62), (3246, 62), (3328, 62), (3336, 62), (3344, 62)]

theorem witness4Part5 : walkM windows4Part5 4398034 536 = some (4451640, 190) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
