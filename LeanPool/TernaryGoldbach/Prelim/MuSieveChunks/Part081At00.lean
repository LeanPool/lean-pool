/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 81 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `65037636` to `65119556`. -/
def windows81Part0 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness81Part0 : walkM windows81Part0 65037636 1656 = some (65119556, 2059) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `65119556` to `65201476`. -/
def windows81Part1 : List (ℕ × ℕ) :=
  [(4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096,
  77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77),
  (4096, 77), (4096, 77), (4096, 77), (4096, 77), (4096, 77)]

theorem witness81Part1 : walkM windows81Part1 65119556 2059 = some (65201476, 2268) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
