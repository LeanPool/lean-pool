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

/-- Window widths and logarithmic thresholds from `97969476` to `98051396`. -/
def windows121Part2 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness121Part2 : walkM windows121Part2 97969476 304 = some (98051396, 448) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `98051396` to `98133316`. -/
def windows121Part3 : List (ℕ × ℕ) :=
  [(4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096,
  80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80),
  (4096, 80), (4096, 80), (4096, 80), (4096, 80), (4096, 80)]

theorem witness121Part3 : walkM windows121Part3 98051396 448 = some (98133316, 682) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
