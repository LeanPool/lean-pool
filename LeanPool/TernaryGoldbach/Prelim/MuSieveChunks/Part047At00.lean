/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.MuSieveChecker

/-! # Kernel checks for packed Möbius sieve record 47 -/

@[expose] public section

namespace TernaryGoldbach.Prelim.MuSieve

/-- Window widths and logarithmic thresholds from `37187033` to `37268902`. -/
def windows47Part0 : List (ℕ × ℕ) :=
  [(4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096,
  74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74), (4096, 74),
  (4096, 74), (4096, 74), (4096, 74), (4093, 74), (4048, 74)]

theorem witness47Part0 : walkM windows47Part0 37187033 1947 = some (37268902, 2250) := by
  decide +kernel

/-- Window widths and logarithmic thresholds from `37268902` to `37348716`. -/
def windows47Part1 : List (ℕ × ℕ) :=
  [(4068, 74), (4062, 74), (4068, 74), (4046, 74), (4010, 74), (3976, 74), (3937, 74), (3939,
  74), (3944, 74), (3977, 74), (4007, 74), (3998, 74), (3996, 74), (3987, 74), (3940, 74),
  (3928, 74), (3945, 74), (3986, 74), (3962, 74), (4038, 74)]

theorem witness47Part1 : walkM windows47Part1 37268902 2250 = some (37348716, 2224) := by
  decide +kernel

end TernaryGoldbach.Prelim.MuSieve
