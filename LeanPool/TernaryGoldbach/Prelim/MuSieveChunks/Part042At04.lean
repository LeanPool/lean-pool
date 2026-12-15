/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 42 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `33460633` to `33542553`. -/
def windows42Part4 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096,
  73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73),
  (4096, 73), (4096, 73), (4096, 73), (4096, 73), (4096, 73)]

theorem witness42Part4 : walkM windows42Part4 33460633 (-1519) = some (33542553, -1077) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `33542553` to `33624473`. -/
def windows42Part5 : List (ℕ × ℕ) :=
  [(4096, 73), (4096, 73), (4096, 73), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74)]

theorem witness42Part5 : walkM windows42Part5 33542553 (-1077) = some (33624473, -954) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
