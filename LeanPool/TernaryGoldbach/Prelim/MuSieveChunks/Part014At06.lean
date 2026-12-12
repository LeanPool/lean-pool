/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 14 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `11037816` to `11119736`. -/
def windows14Part6 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness14Part6 : walkM windows14Part6 11037816 299 = some (11119736, -228) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `11119736` to `11201656`. -/
def windows14Part7 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096,
  67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67),
  (4096, 67), (4096, 67), (4096, 67), (4096, 67), (4096, 67)]

theorem witness14Part7 : walkM windows14Part7 11119736 (-228) = some (11201656, -63) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
