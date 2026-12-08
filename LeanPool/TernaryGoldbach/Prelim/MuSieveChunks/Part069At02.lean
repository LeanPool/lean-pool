/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 69 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `55371076` to `55452996`. -/
def windows69Part2 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness69Part2 : walkM windows69Part2 55371076 994 = some (55452996, 846) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `55452996` to `55534916`. -/
def windows69Part3 : List (ℕ × ℕ) :=
  [(4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096,
  76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76),
  (4096, 76), (4096, 76), (4096, 76), (4096, 76), (4096, 76)]

theorem witness69Part3 : walkM windows69Part3 55452996 846 = some (55534916, 1110) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
