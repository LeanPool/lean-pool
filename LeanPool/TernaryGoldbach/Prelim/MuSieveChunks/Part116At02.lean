/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 116 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `93873476` to `93955396`. -/
def windows116Part2 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness116Part2 : walkM windows116Part2 93873476 2554 = some (93955396, 2687) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `93955396` to `94037316`. -/
def windows116Part3 : List (ℕ × ℕ) :=
  [(4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096,
  79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79),
  (4096, 79), (4096, 79), (4096, 79), (4096, 79), (4096, 79)]

theorem witness116Part3 : walkM windows116Part3 93955396 2687 = some (94037316, 2144) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
