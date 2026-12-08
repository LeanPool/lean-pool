/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 121 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `98297156` to `98379076`. -/
def windows121Part6 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness121Part6 : walkM windows121Part6 98297156 695 = some (98379076, 683) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `98379076` to `98460996`. -/
def windows121Part7 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness121Part7 : walkM windows121Part7 98379076 683 = some (98460996, 527) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
