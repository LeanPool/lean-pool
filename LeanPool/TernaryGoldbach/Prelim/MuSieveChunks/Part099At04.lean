/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 99 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `80110916` to `80192836`. -/
def windows99Part4 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness99Part4 : walkM windows99Part4 80110916 421 = some (80192836, 575) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `80192836` to `80274756`. -/
def windows99Part5 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness99Part5 : walkM windows99Part5 80192836 575 = some (80274756, 509) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
