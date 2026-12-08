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

/-- Window widths and logarithmic thresholds from `28066013` to `28147933`. -/
def windows35Part6 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72)]

theorem witness35Part6 : walkM windows35Part6 28066013 (-5) = some (28147933, -338) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `28147933` to `28229853`. -/
def windows35Part7 : List (ℕ × ℕ) :=
  [(4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096,
  72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72), (4096, 72),
  (4096, 72), (4096, 72), (4096, 73), (4096, 73), (4096, 73)]

theorem witness35Part7 : walkM windows35Part7 28147933 (-338) = some (28229853, -303) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
