/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 54 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `43410756` to `43492676`. -/
def windows54Part6 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness54Part6 : walkM windows54Part6 43410756 560 = some (43492676, 456) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `43492676` to `43574596`. -/
def windows54Part7 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness54Part7 : walkM windows54Part7 43492676 456 = some (43574596, 325) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
