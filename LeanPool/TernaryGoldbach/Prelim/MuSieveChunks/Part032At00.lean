/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 32 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `25116893` to `25198813`. -/
def windows32Part0 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness32Part0 : walkM windows32Part0 25116893 451 = some (25198813, 703) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `25198813` to `25280733`. -/
def windows32Part1 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness32Part1 : walkM windows32Part1 25198813 703 = some (25280733, 759) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
