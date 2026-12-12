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

/-- Window widths and logarithmic thresholds from `43246916` to `43328836`. -/
def windows54Part4 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness54Part4 : walkM windows54Part4 43246916 308 = some (43328836, 431) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `43328836` to `43410756`. -/
def windows54Part5 : List (ℕ × ℕ) :=
  [(4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096,
  75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75),
  (4096, 75), (4096, 75), (4096, 75), (4096, 75), (4096, 75)]

theorem witness54Part5 : walkM windows54Part5 43328836 431 = some (43410756, 560) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
