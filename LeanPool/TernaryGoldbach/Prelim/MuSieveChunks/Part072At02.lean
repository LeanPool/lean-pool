/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 72 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `57828676` to `57910596`. -/
def windows72Part2 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness72Part2 : walkM windows72Part2 57828676 418 = some (57910596, 387) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `57910596` to `57992516`. -/
def windows72Part3 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness72Part3 : walkM windows72Part3 57910596 387 = some (57992516, 570) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
