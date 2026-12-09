/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 15 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `11857016` to `11938936`. -/
def windows15Part6 : List (ℕ × ℕ) :=
  [(4096, 67), (4096, 67), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness15Part6 : walkM windows15Part6 11857016 (-300) = some (11938936, -474) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `11938936` to `12020856`. -/
def windows15Part7 : List (ℕ × ℕ) :=
  [(4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096,
  68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68),
  (4096, 68), (4096, 68), (4096, 68), (4096, 68), (4096, 68)]

theorem witness15Part7 : walkM windows15Part7 11938936 (-474) = some (12020856, -507) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
