/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 10 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `7819722` to `7901642`. -/
def windows10Part2 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness10Part2 : walkM windows10Part2 7819722 (-12) = some (7901642, -211) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7901642` to `7983562`. -/
def windows10Part3 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness10Part3 : walkM windows10Part3 7901642 (-211) = some (7983562, -169) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
