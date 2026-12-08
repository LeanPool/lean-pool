/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 35 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `27738333` to `27820253`. -/
def windows35Part2 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness35Part2 : walkM windows35Part2 27738333 217 = some (27820253, 332) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `27820253` to `27902173`. -/
def windows35Part3 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness35Part3 : walkM windows35Part3 27820253 332 = some (27902173, 285) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
