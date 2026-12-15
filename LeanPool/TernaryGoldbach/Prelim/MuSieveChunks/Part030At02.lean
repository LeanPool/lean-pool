/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 30 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `23642333` to `23724253`. -/
def windows30Part2 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096,
  71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71),
  (4096, 71), (4096, 71), (4096, 71), (4096, 71), (4096, 71)]

theorem witness30Part2 : walkM windows30Part2 23642333 418 = some (23724253, 515) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `23724253` to `23806173`. -/
def windows30Part3 : List (ℕ × ℕ) :=
  [(4096, 71), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness30Part3 : walkM windows30Part3 23724253 515 = some (23806173, 679) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
