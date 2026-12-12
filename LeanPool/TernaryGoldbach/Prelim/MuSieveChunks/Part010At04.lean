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

/-- Window widths and logarithmic thresholds from `7983562` to `8065482`. -/
def windows10Part4 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness10Part4 : walkM windows10Part4 7983562 (-169) = some (8065482, -210) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `8065482` to `8147402`. -/
def windows10Part5 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness10Part5 : walkM windows10Part5 8065482 (-210) = some (8147402, 315) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
