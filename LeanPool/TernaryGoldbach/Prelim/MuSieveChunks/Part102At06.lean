/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 102 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `82732356` to `82814276`. -/
def windows102Part6 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness102Part6 : walkM windows102Part6 82732356 (-37) = some (82814276, -354) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `82814276` to `82896196`. -/
def windows102Part7 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness102Part7 : walkM windows102Part7 82814276 (-354) = some (82896196, -577) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
