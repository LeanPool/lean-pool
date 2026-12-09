/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 17 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `13325000` to `13406920`. -/
def windows17Part6 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness17Part6 : walkM windows17Part6 13325000 (-257) = some (13406920, -238) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `13406920` to `13488840`. -/
def windows17Part7 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness17Part7 : walkM windows17Part7 13406920 (-238) = some (13488840, 55) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
