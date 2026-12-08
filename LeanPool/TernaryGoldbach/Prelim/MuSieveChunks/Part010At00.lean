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

/-- Window widths and logarithmic thresholds from `7655882` to `7737802`. -/
def windows10Part0 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness10Part0 : walkM windows10Part0 7655882 (-228) = some (7737802, -185) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `7737802` to `7819722`. -/
def windows10Part1 : List (ℕ × ℕ) :=
  [(4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096,
  65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65),
  (4096, 65), (4096, 65), (4096, 65), (4096, 65), (4096, 65)]

theorem witness10Part1 : walkM windows10Part1 7737802 (-185) = some (7819722, -12) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
