/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 20 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `15778013` to `15859933`. -/
def windows20Part6 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness20Part6 : walkM windows20Part6 15778013 798 = some (15859933, 695) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `15859933` to `15941853`. -/
def windows20Part7 : List (ℕ × ℕ) :=
  [(4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096,
  69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69),
  (4096, 69), (4096, 69), (4096, 69), (4096, 69), (4096, 69)]

theorem witness20Part7 : walkM windows20Part7 15859933 695 = some (15941853, 685) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
